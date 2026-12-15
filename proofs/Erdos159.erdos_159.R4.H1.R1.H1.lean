import OMAReductions.R_Erdos159_erdos_159_R4_H1_R1
import Mathlib

-- Step Erdos159.erdos_159.R4.H1.R1.H1: hypothesis H1 of reduction Erdos159.erdos_159.R4.H1.R1
-- Credit: @survexman
-- Finite Ramsey argument adapted from proofs/Erdos1014.erdos_1014.variants.upper_bound.lean.

namespace OMA.Erdos159R4H1R1H1

theorem indepSetFree_comap {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} {n : ℕ}
    (f : H ↪g G) : G.IndepSetFree n → H.IndepSetFree n := by
  intro h
  rw [← SimpleGraph.cliqueFree_compl] at h ⊢
  exact SimpleGraph.CliqueFree.comap
    (((SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun f).isContained) h

lemma nbhd_cf {α : Type*} {G : SimpleGraph α} {k : ℕ} (h : G.CliqueFree (k + 1)) (v : α) :
    (G.induce (G.neighborSet v)).CliqueFree k := by
  classical
  exact (SimpleGraph.cliqueFree_induce_iff (G := G) ..).2
    fun t ht hc => h _ (hc.insert fun b hb => ht hb)

lemma nbhd_if {α : Type*} {G : SimpleGraph α} {l : ℕ} (h : G.IndepSetFree (l + 1)) (v : α) :
    (G.induce (Gᶜ.neighborSet v)).IndepSetFree l := by
  rw [← SimpleGraph.cliqueFree_compl]
  convert nbhd_cf (G := Gᶜ) (by simpa using h) v using 1
  ext a b
  simp [Subtype.ext_iff]

def RamseyProperty (k l n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ G.IndepSetFree l)

lemma ramseyProperty_of_card {k l n : ℕ} {α : Type*} [Fintype α]
    (h : n ≤ Fintype.card α) (hp : RamseyProperty k l n) (G : SimpleGraph α) :
    ¬ (G.CliqueFree k ∧ G.IndepSetFree l) := fun hb =>
  let e := SimpleGraph.Embedding.comap
    ((Fin.castLEEmb h).trans (Fintype.equivFin α).symm.toEmbedding) G
  hp _ ⟨hb.1.comap e.isContained, indepSetFree_comap e hb.2⟩

lemma ramseyProperty_mono {k l n m : ℕ} (hnm : n ≤ m) (h : RamseyProperty k l n) :
    RamseyProperty k l m :=
  ramseyProperty_of_card (by simpa using hnm) h

lemma ramseyProperty_succ_succ_of_sum {k l m n : ℕ}
    (hm : RamseyProperty k (l + 1) m)
    (hn : RamseyProperty (k + 1) l n)
    (hpos : 0 < m + n) :
    RamseyProperty (k + 1) (l + 1) (m + n) := by
  intro G hbad
  classical
  let v : Fin (m + n) := ⟨0, hpos⟩
  by_cases hdeg : m ≤ G.degree v
  · exact ramseyProperty_of_card (hdeg.trans (G.card_neighborSet_eq_degree v).ge) hm _
      ⟨nbhd_cf hbad.1 v, indepSetFree_comap (SimpleGraph.Embedding.induce _) hbad.2⟩
  · exact ramseyProperty_of_card
      (by rw [Gᶜ.card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin]; omega) hn _
      ⟨hbad.1.comap (SimpleGraph.Embedding.induce _).isContained, nbhd_if hbad.2 v⟩

theorem ramseyProperty_exists (k l : ℕ) : ∃ n, RamseyProperty k l n := by
  induction k generalizing l with
  | zero => exact ⟨0, fun G hbad => by simpa using hbad.1⟩
  | succ k ih =>
    induction l with
    | zero => exact ⟨0, fun G hbad => hbad.2 ∅ (by simp [SimpleGraph.isNIndepSet_iff])⟩
    | succ l ihl =>
      obtain ⟨m, hm⟩ := ih (l + 1)
      obtain ⟨n, hn⟩ := ihl
      exact ⟨m + (n + 1), ramseyProperty_succ_succ_of_sum hm (ramseyProperty_mono n.le_succ hn)
        (by omega)⟩

lemma ramseyProperty_iff (k l n : ℕ) : RamseyProperty k l n ↔ ∀ C : SimpleGraph (Fin n),
    (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Cᶜ := by
  simp only [RamseyProperty, ← SimpleGraph.cliqueFree_compl, SimpleGraph.cliqueFree_iff,
    SimpleGraph.IsContained, not_and_or, not_isEmpty_iff]

lemma c4_le_k4 : (SimpleGraph.cycleGraph 4).IsContained (SimpleGraph.completeGraph (Fin 4)) :=
  ⟨⟨⟨id, fun h => by simpa using (SimpleGraph.cycleGraph 4).ne_of_adj h⟩, Function.injective_id⟩⟩

lemma km_le_kn {m n : ℕ} (h : m ≤ n) :
    (SimpleGraph.completeGraph (Fin m)).IsContained (SimpleGraph.completeGraph (Fin n)) :=
  ⟨⟨⟨Fin.castLE h, fun hne => by simpa [Fin.ext_iff] using hne⟩, Fin.castLE_injective h⟩⟩

end OMA.Erdos159R4H1R1H1

open OMA.Erdos159R4H1R1H1 in
theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4_H1_R1.H1 := by
  intro m n hmn
  unfold SimpleGraph.graphRamsey
  obtain ⟨N, hN⟩ := ramseyProperty_exists 4 n
  have hS : N ∈ { k : ℕ | ∀ (C : SimpleGraph (Fin k)),
      (SimpleGraph.cycleGraph 4).IsContained C ∨
        (SimpleGraph.completeGraph (Fin n)).IsContained Cᶜ } := by
    intro C
    rcases (ramseyProperty_iff 4 n N).1 hN C with h | h
    · exact Or.inl (c4_le_k4.trans h)
    · exact Or.inr h
  apply Nat.sInf_le
  intro C
  rcases Nat.sInf_mem ⟨N, hS⟩ C with h | h
  · exact Or.inl h
  · exact Or.inr ((km_le_kn hmn).trans h)
