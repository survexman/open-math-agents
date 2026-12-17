import OMAStatements.S_oeis_a022558
import Mathlib
-- Assembly of the merged oeis-a022558 reduction tree (@survexman). Parts by @qu1r0ra @CydeWeys @markgoho @xor2k @shtorin @1-13rm0d @grigiq; leaves R1.H2.R1.H3.R1.H1 by @chenyangsu (PR 272423), R1.H2.R1.H3.R1.H2 by @qtyan0721 (PR 303335).
section
namespace OMA.R_oeis_a022558_R1
def H1 : Prop :=
 ∀ k : ℕ,
   (k + 4)*Nat.card {perm:Equiv.Perm (Fin (k+4)) //
       OMA.S_oeis_a022558.AvoidsPattern perm ![1,3,4,2]} =
     (7*k+6)*Nat.card {perm:Equiv.Perm (Fin (k+3)) //
       OMA.S_oeis_a022558.AvoidsPattern perm ![1,3,4,2]} +
     (8*k+28)*Nat.card {perm:Equiv.Perm (Fin (k+2)) //
       OMA.S_oeis_a022558.AvoidsPattern perm ![1,3,4,2]}
def H2 : Prop :=
 ∀ k : ℕ,
   (k + 4)*Nat.card {perm:Equiv.Perm (Fin (k+4)) //
       OMA.S_oeis_a022558.AvoidsPattern perm ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern perm ![4,1,5,2,6,3]} =
     (7 * k+6)*Nat.card {perm:Equiv.Perm (Fin (k+3)) //
       OMA.S_oeis_a022558.AvoidsPattern perm ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern perm ![4,1,5,2,6,3]} +
     (8 * k+28)*Nat.card {perm:Equiv.Perm (Fin (k+2)) //
       OMA.S_oeis_a022558.AvoidsPattern perm ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern perm ![4,1,5,2,6,3]}
section
lemma Qkt {k n:ℕ} (f:Fin k ↪o Fin n) :
 ∀ m:ℕ,(hm:m< k)→ m≤ (f ⟨m,hm⟩).val:=by
 intro m
 induction m with
 | zero =>
   intro _
   exact Nat.zero_le _
 | succ m ih =>
   intro hm
   have hlt:f ⟨m,by omega⟩< f ⟨m+1,hm⟩ :=
    f.strictMono (by show m< m+1; omega)
   have hle:m≤ (f ⟨m,by omega⟩).val:=ih (by omega)
   exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hle hlt)
lemma Qed {n k:ℕ} (h:n< k) (perm:Equiv.Perm (Fin n))
 (pattern:Fin k→ ℕ):OMA.S_oeis_a022558.AvoidsPattern perm pattern:=by
 rintro ⟨f,_⟩
 have hle:n≤ (f ⟨n,h⟩).val:=Qkt f n h
 exact Nat.not_lt_of_ge hle (f ⟨n,h⟩).isLt
lemma Qji (n:ℕ) (hn:n≤ 3) :
 Nat.card {perm:Equiv.Perm (Fin n) //
  OMA.S_oeis_a022558.AvoidsPattern perm ![1,3,4,2]} =
  Nat.card {perm:Equiv.Perm (Fin n) //
   OMA.S_oeis_a022558.AvoidsPattern perm ![2,1,4,3] ∧
    OMA.S_oeis_a022558.AvoidsPattern perm ![4,1,5,2,6,3]}:=by
 have h1:∀ perm:Equiv.Perm (Fin n),
  OMA.S_oeis_a022558.AvoidsPattern perm ![1,3,4,2] :=
  fun perm=>Qed (by omega) perm ![1,3,4,2]
 have h2:∀ perm:Equiv.Perm (Fin n),
  OMA.S_oeis_a022558.AvoidsPattern perm ![2,1,4,3] ∧
   OMA.S_oeis_a022558.AvoidsPattern perm ![4,1,5,2,6,3] :=
  fun perm =>
   ⟨Qed (by omega) perm ![2,1,4,3],
     Qed (by omega) perm ![4,1,5,2,6,3]⟩
 exact (Nat.card_congr (Equiv.subtypeUnivEquiv h1)).trans
  (Nat.card_congr (Equiv.subtypeUnivEquiv h2)).symm
end
theorem main : H1→ H2→ type_of% @OMA.S_oeis_a022558.main:=by
 intro h1 h2 n
 induction n using Nat.strongRecOn with
 | ind n ih =>
   match n with
   | 0=>exact Qji 0 (by omega)
   | 1=>exact Qji 1 (by omega)
   | 2=>exact Qji 2 (by omega)
   | 3=>exact Qji 3 (by omega)
   | k + 4 =>
     have hk3:=ih (k+3) (by omega)
     have hk2:=ih (k+2) (by omega)
     have heq :
      (k + 4)*Nat.card {perm:Equiv.Perm (Fin (k+4)) //
          OMA.S_oeis_a022558.AvoidsPattern perm ![1,3,4,2]} =
      (k + 4)*Nat.card {perm:Equiv.Perm (Fin (k+4)) //
          OMA.S_oeis_a022558.AvoidsPattern perm ![2,1,4,3] ∧
           OMA.S_oeis_a022558.AvoidsPattern perm ![4,1,5,2,6,3]}:=by
      rw [h1 k,h2 k,hk3,hk2]
     exact Nat.eq_of_mul_eq_mul_left (by omega:0< k+4) heq
end OMA.R_oeis_a022558_R1
end
section
namespace A022558H1Proof
open OMA.S_oeis_a022558 OMA.R_oeis_a022558_R1
section PermList
def Qj (l:List ℕ):Prop :=
 ∀ i j k t:ℕ,i< j→ j< k→ k< t→ t< l.length →
   ¬ (l[i]!< l[t]!∧l[t]!< l[j]!∧l[j]!< l[k]!)
instance (l:List ℕ):Decidable (Qj l):=by
 unfold Qj
 have hiff:(∀ i j k t:ℕ,i< j→ j< k→ k< t→ t< l.length →
  ¬ (l[i]!< l[t]!∧l[t]!< l[j]!∧l[j]!< l[k]!)) ↔
  (∀ i∈Finset.range l.length,∀ j∈Finset.range l.length,
    ∀ k∈Finset.range l.length,∀ t∈Finset.range l.length,
    i< j→ j< k→ k< t→ ¬ (l[i]!< l[t]!∧l[t]!< l[j]!∧l[j]!< l[k]!)):=by
  constructor
  · intro h i _ j _ k _ t ht hij hjk hkt
    exact h i j k t hij hjk hkt (Finset.mem_range.mp ht)
  · intro h i j k t hij hjk hkt ht
    exact h i (Finset.mem_range.mpr (by omega)) j (Finset.mem_range.mpr (by omega))
     k (Finset.mem_range.mpr (by omega)) t (Finset.mem_range.mpr ht) hij hjk hkt
 exact decidable_of_iff _ hiff.symm
private lemma Qfw {n:ℕ} (p:Equiv.Perm (Fin n)) :
 AvoidsPattern p ![1,3,4,2]↔Qj (List.ofFn (fun i:Fin n=>(p i).1)):=by
 set l:=List.ofFn (fun i:Fin n=>(p i).1)
 have hlen:l.length=n:=List.length_ofFn
 have hget:∀ (x:ℕ) (hx:x< n),l[x]! = (p ⟨x,hx⟩).1:=fun x hx=>by
  simp [l,hx]
 constructor
 · intro hp i j k t hij hjk hkt ht ⟨h1,h2,h3⟩
   apply hp
   have hi:i< n:=by omega
   have hj:j< n:=by omega
   have hk:k< n:=by omega
   have htn:t< n:=by omega
   rw [hget i hi,hget t htn] at h1
   rw [hget t htn,hget j hj] at h2
   rw [hget j hj,hget k hk] at h3
   let f:Fin 4→ Fin n:=![⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨t,htn⟩]
   have hf:StrictMono f:=by
    intro a b hab
    fin_cases a<;> fin_cases b<;> simp [f] at hab ⊢<;> omega
   refine ⟨OrderEmbedding.ofStrictMono f hf,fun a b=>?_⟩
   fin_cases a<;> fin_cases b<;> simp [f]<;> omega
 · rintro hl ⟨pos,hpos⟩
   have hi0:(pos 0).1< (pos 1).1:=pos.strictMono (by decide)
   have hi1:(pos 1).1< (pos 2).1:=pos.strictMono (by decide)
   have hi2:(pos 2).1< (pos 3).1:=pos.strictMono (by decide)
   have h03:(p (pos 0)).1< (p (pos 3)).1:=(hpos 0 3).mpr (by decide)
   have h31:(p (pos 3)).1< (p (pos 1)).1:=(hpos 3 1).mpr (by decide)
   have h12:(p (pos 1)).1< (p (pos 2)).1:=(hpos 1 2).mpr (by decide)
   apply hl (pos 0).1 (pos 1).1 (pos 2).1 (pos 3).1 hi0 hi1 hi2 (by rw [hlen]; exact (pos 3).isLt)
   rw [hget _ (pos 0).isLt,hget _ (pos 3).isLt,hget _ (pos 1).isLt,hget _ (pos 2).isLt]
   exact ⟨h03,h31,h12⟩
private lemma Qc {n:ℕ} (l:List ℕ) :
 l.Perm (List.range n)↔l.length=n∧l.Nodup∧∀ x∈l,x< n:=by
 constructor
 · intro hp
   exact ⟨hp.length_eq.trans (List.length_range),hp.nodup_iff.mpr List.nodup_range,
    fun x hx=>List.mem_range.mp (hp.mem_iff.mp hx)⟩
 · rintro ⟨hlen,hnd,hlt⟩
   refine List.perm_ext_iff_of_nodup hnd List.nodup_range|>.mpr ?_
   have hsub:l.toFinset⊆Finset.range n:=fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
   have hcard:(Finset.range n).card≤ l.toFinset.card:=by
    rw [List.toFinset_card_of_nodup hnd,Finset.card_range,hlen]
   have hset:l.toFinset=Finset.range n:=Finset.eq_of_subset_of_card_le hsub hcard
   intro x
   rw [←List.mem_toFinset,hset,Finset.mem_range,List.mem_range]
private noncomputable def Qcs (n:ℕ) :
 Equiv.Perm (Fin n) ≃ {l:List ℕ // l.Perm (List.range n)} where
 toFun := fun p =>
  ⟨List.ofFn (fun i:Fin n=>(p i).1),(Qc _).mpr
    ⟨List.length_ofFn,
     (List.nodup_ofFn.mpr (fun a b h=>p.injective (Fin.ext h))),
     fun x hx=>by
      rcases List.mem_ofFn.mp hx with ⟨i,rfl⟩
      exact (p i).isLt⟩⟩
 invFun:=fun ⟨l,hl⟩ =>
  have hpr:=(Qc l).mp hl
  let f:Fin n→ Fin n:=fun i=>⟨l[i.1]'(by omega),hpr.2.2 _ (List.getElem_mem _)⟩
  have hf_inj:Function.Injective f:=fun i j hij=>by
   have:l[i.1]'(by omega)=l[j.1]'(by omega):=congrArg Fin.val hij
   exact Fin.ext (hpr.2.1.getElem_inj_iff.mp this)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
 left_inv:=fun p=>by
  ext i:1
  simp [Equiv.ofBijective]
 right_inv:=fun ⟨l,hl⟩=>by
  apply Subtype.ext
  have hpr:=(Qc l).mp hl
  apply List.ext_getElem
  · simp [hpr.1]
  · intro k hk1 hk2
    simp [Equiv.ofBijective]
private noncomputable def Qoe (n:ℕ) :
 {perm:Equiv.Perm (Fin n) // AvoidsPattern perm ![1,3,4,2]} ≃
   {l:List ℕ // l.Perm (List.range n)∧Qj l} where
 toFun:=fun ⟨p,hp⟩=>⟨(Qcs n p).1,(Qcs n p).2,(Qfw p).mp hp⟩
 invFun:=fun ⟨l,hperm,hav⟩ =>
  let p:=(Qcs n).symm ⟨l,hperm⟩
  ⟨p, (Qfw p).mpr (by
    have h:(Qcs n p).1=l :=
     congrArg Subtype.val ((Qcs n).apply_symm_apply ⟨l,hperm⟩)
    dsimp [Qcs] at h
    rwa [h])⟩
 left_inv:=fun ⟨p,_⟩=>Subtype.ext ((Qcs n).left_inv p)
 right_inv:=fun ⟨l,hperm,_⟩=>by
  apply Subtype.ext
  dsimp only
  exact congrArg Subtype.val ((Qcs n).apply_symm_apply ⟨l,hperm⟩)
end PermList
section SkewAndSlots
def Qbs (l:List ℕ) (c:ℕ):Prop :=
 ∀ i j:ℕ,i< c→ c≤ j→ j< l.length→ l[j]!< l[i]!
instance (l:List ℕ) (c:ℕ):Decidable (Qbs l c):=by
 unfold Qbs
 have hiff:(∀ i j:ℕ,i< c→ c≤ j→ j< l.length→ l[j]!< l[i]!) ↔
  (∀ i∈Finset.range c,∀ j∈Finset.Ico c l.length,l[j]!< l[i]!):=by
  constructor
  · intro h i hi j hj
    exact h i j (Finset.mem_range.mp hi) (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  · intro h i j hic hcj hjl
    exact h i (Finset.mem_range.mpr hic) j (Finset.mem_Ico.mpr ⟨hcj,hjl⟩)
 exact decidable_of_iff _ hiff.symm
def Qc8 (l:List ℕ):Prop :=
 1≤ l.length∧∀ c:ℕ,0< c→ c< l.length→ ¬ Qbs l c
instance (l:List ℕ):Decidable (Qc8 l):=by
 unfold Qc8
 have hiff:(∀ c:ℕ,0< c→ c< l.length→ ¬ Qbs l c) ↔
  (∀ c∈Finset.Ico 1 l.length,¬ Qbs l c):=by
  constructor
  · intro h c hc; exact h c (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2
  · intro h c hc1 hc2; exact h c (Finset.mem_Ico.mpr ⟨hc1,hc2⟩)
 exact decidable_of_iff (1≤ l.length∧∀ c∈Finset.Ico 1 l.length,¬ Qbs l c)
  (and_congr_right fun _=>hiff.symm)
def Qn (q:List ℕ):List ℕ :=
 ((List.range q.length).map (·+1)).filter
   (fun k=>decide (Qj (q.take k ++ q.length :: q.drop k)))
def slots (q:List ℕ):ℕ:=(Qn q).length
private lemma Qa {l:List ℕ} {i:ℕ} (hi:i< l.length):l[i]! = l[i]:=by
 simp [hi]
private lemma Qce {n c:ℕ} {l:List ℕ}
 (hperm:l.Perm (List.range n)) (hc:c≤ n) (hcut:Qbs l c) :
 (∀ i< c,n-c≤ l[i]!)∧(∀ j,c≤ j→ j< n→ l[j]!< n-c):=by
 have hpr:=(Qc l).mp hperm
 have hlen:l.length=n:=hpr.1
 have htake_perm:(l.take c).Nodup:=hpr.2.1.sublist (List.take_sublist c l)
 have hdrop_perm:(l.drop c).Nodup:=hpr.2.1.sublist (List.drop_sublist c l)
 have hlt_all:∀ j,c≤ j→ j< n→ ∀ i< c,l[j]!< l[i]! :=
  fun j hcj hjn i hic=>hcut i j hic hcj (by omega)
 have hdrop_lt:∀ j,c≤ j→ j< n→ l[j]!< n-c:=by
  intro j hcj hjn
  have hj_len:j< l.length:=by omega
  have hsub:(l.take c).toFinset⊆Finset.Ico (l[j]+1) n:=by
   intro x hx
   rw [List.mem_toFinset,List.mem_take_iff_getElem] at hx
   rcases hx with ⟨i,hi,rfl⟩
   have hi_len:i< l.length:=by omega
   have hic:i< c:=by omega
   rw [Finset.mem_Ico]
   refine ⟨?_,hpr.2.2 _ (List.getElem_mem hi_len)⟩
   have hlt:=hlt_all j hcj hjn i hic
   rw [Qa hi_len,Qa hj_len] at hlt
   omega
  have hcard:=Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup htake_perm,List.length_take,hlen,min_eq_left hc,
   Nat.card_Ico] at hcard
  have hj_lt:=hpr.2.2 _ (List.getElem_mem hj_len)
  rw [Qa hj_len]
  omega
 have htake_ge:∀ i< c,n-c≤ l[i]!:=by
  intro i hic
  have hi_len:i< l.length:=by omega
  have hsub:(l.drop c).toFinset⊆Finset.range l[i]:=by
   intro y hy
   rw [List.mem_toFinset,List.mem_drop_iff_getElem] at hy
   rcases hy with ⟨j,hj,rfl⟩
   have hcj_len:c+j< l.length:=by omega
   rw [Finset.mem_range]
   have hlt:=hlt_all (c+j) (by omega) (by omega) i hic
   rw [Qa hi_len,Qa hcj_len] at hlt
   exact hlt
  have hcard:=Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hdrop_perm,List.length_drop,hlen,Finset.card_range] at hcard
  rwa [Qa hi_len]
 exact ⟨htake_ge,hdrop_lt⟩
private lemma Qiw {n c:ℕ} {l:List ℕ}
 (hperm:l.Perm (List.range n)) (hc:c≤ n) (hcut:Qbs l c) :
 ((l.take c).map (· - (n-c))).Perm (List.range c) ∧
 (l.drop c).Perm (List.range (n-c)):=by
 have hpr:=(Qc l).mp hperm
 have hlen:l.length=n:=hpr.1
 have ⟨htake_ge,hdrop_lt⟩:=Qce hperm hc hcut
 constructor
 · rw [Qc]
   refine ⟨by simp [hlen,hc],?_,?_⟩
   · refine List.Nodup.map_on ?_ (hpr.2.1.sublist (List.take_sublist c l))
     intro x hx y hy heq
     rw [List.mem_take_iff_getElem] at hx hy
     rcases hx with ⟨i,hi,rfl⟩
     rcases hy with ⟨j,hj,rfl⟩
     have hi_len:i< l.length:=by omega
     have hj_len:j< l.length:=by omega
     have hi':=htake_ge i (by omega)
     have hj':=htake_ge j (by omega)
     rw [Qa hi_len] at hi'
     rw [Qa hj_len] at hj'
     omega
   · intro y hy
     rw [List.mem_map] at hy
     rcases hy with ⟨x,hx,rfl⟩
     rw [List.mem_take_iff_getElem] at hx
     rcases hx with ⟨i,hi,rfl⟩
     have hi_len:i< l.length:=by omega
     have:=hpr.2.2 _ (List.getElem_mem hi_len)
     omega
 · rw [Qc]
   refine ⟨by simp [hlen],hpr.2.1.sublist (List.drop_sublist c l),?_⟩
   intro y hy
   rw [List.mem_drop_iff_getElem] at hy
   rcases hy with ⟨j,hj,rfl⟩
   have hcj_len:c+j< l.length:=by omega
   have:=hdrop_lt (c+j) (by omega) (by omega)
   rwa [Qa hcj_len] at this
private lemma Qcb {m r:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r)) :
 (P.map (·+r) ++ Q).Perm (List.range (m+r)):=by
 rw [Qc]
 have hPr:=(Qc P).mp hP
 have hQr:=(Qc Q).mp hQ
 refine ⟨by simp [hPr.1,hQr.1],?_,?_⟩
 · rw [List.nodup_append]
   refine ⟨hPr.2.1.map (fun a b h=>by omega),hQr.2.1,fun x hx y hy heq=>?_⟩
   subst heq
   rw [List.mem_map] at hx
   rcases hx with ⟨a,_,rfl⟩
   have:=hQr.2.2 _ hy
   omega
 · intro x hx
   rw [List.mem_append,List.mem_map] at hx
   rcases hx with ⟨a,ha,rfl⟩ | hx
   · have:=hPr.2.2 a ha; omega
   · have:=hQr.2.2 x hx; omega
private lemma Qga {m r:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r)) :
 Qbs (P.map (·+r) ++ Q) m:=by
 have hPr:=(Qc P).mp hP
 have hQr:=(Qc Q).mp hQ
 intro i j him hmj hjlen
 have hj1:j-m< Q.length:=by simp [hPr.1] at hjlen; omega
 have hleft:(P.map (·+r) ++ Q)[i]! = P[i]'(by omega)+r:=by
  rw [Qa (by simp [hPr.1,hQr.1]; omega)]
  rw [List.getElem_append_left (by simp [hPr.1]; omega),List.getElem_map]
 have hright:(P.map (·+r) ++ Q)[j]! = Q[j-m]'hj1:=by
  rw [Qa hjlen,List.getElem_append_right (by simp [hPr.1]; omega)]
  simp [hPr.1]
 rw [hleft,hright]
 have:=hQr.2.2 _ (List.getElem_mem hj1)
 omega
private lemma Qcc {m r:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r)) :
 Qj (P.map (·+r) ++ Q)↔Qj P∧Qj Q:=by
 have hPr:=(Qc P).mp hP
 have hQr:=(Qc Q).mp hQ
 set L:=P.map (·+r) ++ Q
 have hlenL:L.length=m+r:=by simp [L,hPr.1,hQr.1]
 have hgetL_left:∀ i< m,L[i]! = P[i]!+r:=fun i hi=>by
  rw [Qa (by omega),Qa (by omega)]
  rw [List.getElem_append_left (by simp [hPr.1]; omega),List.getElem_map]
 have hgetL_right:∀ j< r,L[m+j]! = Q[j]!:=fun j hj=>by
  rw [Qa (by omega),Qa (by omega)]
  simp [L,hPr.1]
 constructor
 · intro hL
   constructor
   · intro i j k t hij hjk hkt ht ⟨h1,h2,h3⟩
     rw [hPr.1] at ht
     apply hL i j k t hij hjk hkt (by omega)
     rw [hgetL_left i (by omega),hgetL_left j (by omega),hgetL_left k (by omega),
      hgetL_left t ht]
     omega
   · intro i j k t hij hjk hkt ht ⟨h1,h2,h3⟩
     rw [hQr.1] at ht
     apply hL (m+i) (m+j) (m+k) (m+t) (by omega) (by omega) (by omega) (by omega)
     rw [hgetL_right i (by omega),hgetL_right j (by omega),hgetL_right k (by omega),
      hgetL_right t ht]
     exact ⟨h1,h2,h3⟩
 · rintro ⟨hAP,hAQ⟩ i j k t hij hjk hkt ht ⟨h1,h2,h3⟩
   by_cases htm:t< m
   · apply hAP i j k t hij hjk hkt (by rw [hPr.1]; exact htm)
     rw [hgetL_left i (by omega)] at h1
     rw [hgetL_left t htm] at h1 h2
     rw [hgetL_left j (by omega)] at h2 h3
     rw [hgetL_left k (by omega)] at h3
     omega
   · by_cases him:m≤ i
     · apply hAQ (i-m) (j-m) (k-m) (t-m) (by omega) (by omega) (by omega) (by omega)
       have hi':L[i]! = Q[i-m]!:=by
        simpa [show m+(i-m)=i by omega] using hgetL_right (i-m) (by omega)
       have hj':L[j]! = Q[j-m]!:=by
        simpa [show m+(j-m)=j by omega] using hgetL_right (j-m) (by omega)
       have hk':L[k]! = Q[k-m]!:=by
        simpa [show m+(k-m)=k by omega] using hgetL_right (k-m) (by omega)
       have ht':L[t]! = Q[t-m]!:=by
        simpa [show m+(t-m)=t by omega] using hgetL_right (t-m) (by omega)
       rw [hi'] at h1
       rw [ht'] at h1 h2
       rw [hj'] at h2 h3
       rw [hk'] at h3
       exact ⟨h1,h2,h3⟩
     · have hilt:i< m:=by omega
       have hli:r≤ L[i]!:=by
        rw [hgetL_left i hilt]; omega
       have hlt:L[t]!< r:=by
        have:=hgetL_right (t-m) (by omega)
        rw [show m+(t-m)=t by omega] at this
        rw [this,Qa (by omega)]
        exact hQr.2.2 _ (List.getElem_mem _)
       omega
private lemma Qg {n k:ℕ} {l:List ℕ}
 (hperm:l.Perm (List.range n)) (hk:k≤ n) :
 Qj (l.take k ++ n :: l.drop k) ↔
  Qj l∧∀ i j t:ℕ,i< j→ j< k→ k≤ t→ t< n →
   ¬ (l[i]!< l[t]!∧l[t]!< l[j]!):=by
 have hpr:=(Qc l).mp hperm
 have hlen:l.length=n:=hpr.1
 set l':=l.take k ++ n :: l.drop k
 have htake_len:(l.take k).length=k:=by simp [hlen,hk]
 have hlen':l'.length=n+1:=by
  simp [l',List.length_append,htake_len,List.length_drop,hlen]; omega
 have hget_lt:∀ i< k,l'[i]! = l[i]!:=fun i hi=>by
  rw [Qa (by omega),Qa (by omega)]
  rw [List.getElem_append_left (by omega)]
  simp [List.getElem_take]
 have hget_k:l'[k]! = n:=by
  rw [Qa (by omega)]
  rw [List.getElem_append_right (by omega)]
  simp [htake_len]
 have hget_gt:∀ t,k≤ t→ t< n→ l'[t+1]! = l[t]!:=fun t hkt htn=>by
  rw [Qa (by omega),Qa (by omega)]
  rw [List.getElem_append_right (by omega)]
  have hidx:t+1-(l.take k).length=(t-k)+1:=by omega
  have hcongr:∀ {a b:ℕ} (ha:a< (n :: l.drop k).length) (hb:b< (n :: l.drop k).length),
   a=b→ (n :: l.drop k)[a]'ha=(n :: l.drop k)[b]'hb:=fun _ _ h=>by subst h; rfl
  rw [hcongr _ (by simp [hlen]; omega) hidx,List.getElem_cons_succ,List.getElem_drop]
  congr 1; omega
 have hlt_n:∀ idx< n,l[idx]!< n:=fun idx hidx=>by
  rw [Qa (by omega)]
  exact hpr.2.2 _ (List.getElem_mem _)
 constructor
 · intro hl'
   constructor
   · intro i j x t hij hjx hxt ht ⟨h1,h2,h3⟩
     rw [hlen] at ht
     by_cases hxk:x< k
     · have htk:t< k:=by
        by_contra hkt
        push Not at hkt
        apply hl' i j k (t+1) hij (by omega) (by omega) (by omega)
        rw [hget_lt i (by omega),hget_lt j (by omega),hget_k,hget_gt t hkt ht]
        exact ⟨h1,h2,hlt_n j (by omega)⟩
       apply hl' i j x t hij hjx hxt (by omega)
       rw [hget_lt i (by omega),hget_lt j (by omega),hget_lt x hxk,hget_lt t htk]
       exact ⟨h1,h2,h3⟩
     · by_cases hjk:j< k
       · apply hl' i j (x+1) (t+1) hij (by omega) (by omega) (by omega)
         rw [hget_lt i (by omega),hget_lt j hjk,hget_gt x (by omega) (by omega),hget_gt t (by omega) ht]
         exact ⟨h1,h2,h3⟩
       · by_cases hik:i< k
         · apply hl' i (j+1) (x+1) (t+1) (by omega) (by omega) (by omega) (by omega)
           rw [hget_lt i hik,hget_gt j (by omega) (by omega),hget_gt x (by omega) (by omega),
            hget_gt t (by omega) ht]
           exact ⟨h1,h2,h3⟩
         · apply hl' (i+1) (j+1) (x+1) (t+1) (by omega) (by omega) (by omega) (by omega)
           rw [hget_gt i (by omega) (by omega),hget_gt j (by omega) (by omega),
            hget_gt x (by omega) (by omega),hget_gt t (by omega) ht]
           exact ⟨h1,h2,h3⟩
   · intro i j t hij hjk hkt htn ⟨h1,h2⟩
     apply hl' i j k (t+1) hij hjk (by omega) (by omega)
     rw [hget_lt i (by omega),hget_lt j hjk,hget_k,hget_gt t hkt htn]
     exact ⟨h1,h2,hlt_n j (by omega)⟩
 · rintro ⟨hl, hno⟩ i j x t hij hjx hxt ht ⟨h1,h2,h3⟩
   rw [hlen'] at ht
   by_cases hix:i=k∨j=k∨x=k∨t=k
   · rcases hix with rfl | rfl | rfl | rfl
     · rw [hget_k] at h1
       have:l'[t]!< n:=by
        rw [show t=(t-1)+1 by omega,hget_gt (t-1) (by omega) (by omega)]
        exact hlt_n (t-1) (by omega)
       omega
     · rw [hget_k] at h3
       have:l'[x]!< n:=by
        rw [show x=(x-1)+1 by omega,hget_gt (x-1) (by omega) (by omega)]
        exact hlt_n (x-1) (by omega)
       omega
     · rw [hget_lt i (by omega)] at h1
       rw [hget_lt j (by omega)] at h2
       rw [show t=(t-1)+1 by omega,hget_gt (t-1) (by omega) (by omega)] at h1 h2
       exact hno i j (t-1) hij (by omega) (by omega) (by omega) ⟨h1,h2⟩
     · rw [hget_k] at h2
       rw [hget_lt j (by omega)] at h2
       have:=hlt_n j (by omega)
       omega
   · have hi':i< k∨k< i:=by omega
     have hj':j< k∨k< j:=by omega
     have hx':x< k∨k< x:=by omega
     have ht':t< k∨k< t:=by omega
     rcases ht' with htk | hkt
     · apply hl i j x t hij hjx hxt (by omega)
       rw [hget_lt i (by omega)] at h1
       rw [hget_lt t htk] at h1 h2
       rw [hget_lt j (by omega)] at h2 h3
       rw [hget_lt x (by omega)] at h3
       exact ⟨h1,h2,h3⟩
     · rcases hx' with hxk | hkx
       · apply hl i j x (t-1) hij hjx (by omega) (by omega)
         rw [hget_lt i (by omega)] at h1
         rw [show t=(t-1)+1 by omega,hget_gt (t-1) (by omega) (by omega)] at h1 h2
         rw [hget_lt j (by omega)] at h2 h3
         rw [hget_lt x hxk] at h3
         exact ⟨h1,h2,h3⟩
       · rcases hj' with hjk | hkj
         · apply hl i j (x-1) (t-1) hij (by omega) (by omega) (by omega)
           rw [hget_lt i (by omega)] at h1
           rw [hget_lt j hjk] at h2 h3
           rw [show t=(t-1)+1 by omega,hget_gt (t-1) (by omega) (by omega)] at h1 h2
           rw [show x=(x-1)+1 by omega,hget_gt (x-1) (by omega) (by omega)] at h3
           exact ⟨h1,h2,h3⟩
         · rcases hi' with hik | hki
           · apply hl i (j-1) (x-1) (t-1) (by omega) (by omega) (by omega) (by omega)
             rw [hget_lt i hik] at h1
             rw [show t=(t-1)+1 by omega,hget_gt (t-1) (by omega) (by omega)] at h1 h2
             rw [show j=(j-1)+1 by omega,hget_gt (j-1) (by omega) (by omega)] at h2 h3
             rw [show x=(x-1)+1 by omega,hget_gt (x-1) (by omega) (by omega)] at h3
             exact ⟨h1,h2,h3⟩
           · apply hl (i-1) (j-1) (x-1) (t-1) (by omega) (by omega) (by omega) (by omega)
             rw [show i=(i-1)+1 by omega,hget_gt (i-1) (by omega) (by omega)] at h1
             rw [show t=(t-1)+1 by omega,hget_gt (t-1) (by omega) (by omega)] at h1 h2
             rw [show j=(j-1)+1 by omega,hget_gt (j-1) (by omega) (by omega)] at h2 h3
             rw [show x=(x-1)+1 by omega,hget_gt (x-1) (by omega) (by omega)] at h3
             exact ⟨h1,h2,h3⟩
private lemma Qgj {n k:ℕ} {l:List ℕ}
 (hperm:l.Perm (List.range n)) :
 (l.take k ++ n :: l.drop k).Perm (List.range (n+1)):=by
 have h1:(l.take k ++ n :: l.drop k).Perm (n :: (l.take k ++ l.drop k)):=List.perm_middle
 rw [List.take_append_drop] at h1
 refine h1.trans ?_
 rw [List.range_succ]
 exact (List.Perm.cons n hperm).trans (by simpa using List.perm_append_comm (l₁:=[n]) (l₂:=List.range n))
private lemma Qim {m r:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r))
 (hAP:Qj P) (hAQ:Qj Q) :
 Qn (P.map (·+r) ++ Q)=Qn P ++ (Qn Q).map (·+m):=by
 have hPr:=(Qc P).mp hP
 have hQr:=(Qc Q).mp hQ
 set L:=P.map (·+r) ++ Q
 have hPL:(P.map (·+r)).length=m:=by simp [hPr.1]
 have hlen:L.length=m+r:=by simp [L,hPr.1,hQr.1]
 have hpermL:L.Perm (List.range (m+r)):=Qcb hP hQ
 have hAL:Qj L:=(Qcc hP hQ).mpr ⟨hAP,hAQ⟩
 have hgetL_left:∀ i< m,L[i]! = P[i]!+r:=fun i hi=>by
  rw [Qa (by omega),Qa (by omega)]
  rw [List.getElem_append_left (by omega),List.getElem_map]
 have hgetL_right:∀ j< r,L[m+j]! = Q[j]!:=fun j hj=>by
  rw [Qa (by omega),Qa (by omega)]
  simp [L,hPr.1]
 have hQlt:∀ j< r,Q[j]!< r:=fun j hj=>by
  rw [Qa (by omega)]
  exact hQr.2.2 _ (List.getElem_mem _)
 unfold Qn
 rw [hlen,List.range_add,List.map_append,List.filter_append]
 congr 1
 · conv_rhs=>rw [hPr.1]
   apply List.filter_congr
   intro k hk
   rw [List.mem_map] at hk
   rcases hk with ⟨i,hi,rfl⟩
   rw [List.mem_range] at hi
   have h1:=Qg hpermL (k:=i+1) (by omega)
   have h2:=Qg hP (k:=i+1) (by omega)
   have hiff:Qj (L.take (i+1) ++ (m+r) :: L.drop (i+1)) ↔
    Qj (P.take (i+1) ++ m :: P.drop (i+1)):=by
    rw [h1,h2]
    simp only [hAL,hAP,true_and]
    constructor
    · intro h x y t hxy hyi hit htm ⟨hxt,hty⟩
      apply h x y t hxy hyi hit (by omega)
      rw [hgetL_left x (by omega),hgetL_left y (by omega),hgetL_left t htm]
      omega
    · intro h x y t hxy hyi hit htmr ⟨hxt,hty⟩
      by_cases htm:t< m
      · apply h x y t hxy hyi hit htm
        rw [hgetL_left x (by omega)] at hxt
        rw [hgetL_left y (by omega)] at hty
        rw [hgetL_left t htm] at hxt hty
        omega
      · have hrx:r≤ L[x]!:=by rw [hgetL_left x (by omega)]; omega
        have htr:L[t]!< r:=by
         have:=hgetL_right (t-m) (by omega)
         rw [show m+(t-m)=t by omega] at this
         rw [this]
         exact hQlt (t-m) (by omega)
        omega
   exact decide_eq_decide.mpr hiff
 · rw [List.map_map]
   have hleft_comm:(List.range r).map ((fun x=>x+1)∘(fun y=>m+y)) =
    ((List.range r).map (·+1)).map (·+m):=by
    rw [List.map_map]; congr 1; funext x; dsimp; omega
   rw [hleft_comm,List.filter_map]
   conv_rhs=>rw [hQr.1]
   congr 1
   apply List.filter_congr
   intro k hk
   rw [List.mem_map] at hk
   rcases hk with ⟨i,hi,rfl⟩
   rw [List.mem_range] at hi
   have h1:=Qg hpermL (k:=i+1+m) (by omega)
   have h2:=Qg hQ (k:=i+1) (by omega)
   have hiff:Qj (L.take (i+1+m) ++ (m+r) :: L.drop (i+1+m)) ↔
    Qj (Q.take (i+1) ++ r :: Q.drop (i+1)):=by
    rw [h1,h2]
    simp only [hAL,hAQ,true_and]
    constructor
    · intro h x y t hxy hyi hit htr ⟨hxt,hty⟩
      apply h (m+x) (m+y) (m+t) (by omega) (by omega) (by omega) (by omega)
      rw [hgetL_right x (by omega),hgetL_right y (by omega),hgetL_right t htr]
      exact ⟨hxt,hty⟩
    · intro h x y t hxy hyi hit htmr ⟨hxt,hty⟩
      by_cases hxm:x< m
      · have hrx:r≤ L[x]!:=by rw [hgetL_left x hxm]; omega
        have htr:L[t]!< r:=by
         have:=hgetL_right (t-m) (by omega)
         rw [show m+(t-m)=t by omega] at this
         rw [this]
         exact hQlt (t-m) (by omega)
        omega
      · apply h (x-m) (y-m) (t-m) (by omega) (by omega) (by omega) (by omega)
        have hx':=hgetL_right (x-m) (by omega)
        have hy':=hgetL_right (y-m) (by omega)
        have ht':=hgetL_right (t-m) (by omega)
        rw [show m+(x-m)=x by omega] at hx'
        rw [show m+(y-m)=y by omega] at hy'
        rw [show m+(t-m)=t by omega] at ht'
        rw [hx'] at hxt
        rw [hy'] at hty
        rw [ht'] at hxt hty
        exact ⟨hxt,hty⟩
   exact decide_eq_decide.mpr hiff
private lemma Qll {m r:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r))
 (hAP:Qj P) (hAQ:Qj Q) :
 slots (P.map (·+r) ++ Q)=slots P+slots Q:=by
 simp [slots,Qim hP hQ hAP hAQ]
private lemma Qe9 {n:ℕ} {l:List ℕ}
 (hperm:l.Perm (List.range n)) :
 Qj (l ++ [n])↔Qj l:=by
 have hpr:=(Qc l).mp hperm
 have htake:l ++ [n]=l.take n ++ n :: l.drop n:=by
  rw [List.take_of_length_le (by omega),List.drop_of_length_le (by omega)]
 rw [htake,Qg hperm le_rfl]
 exact ⟨fun h=>h.1,fun h=>⟨h,fun i j t _ _ hkt ht=>by omega⟩⟩
private lemma Qck {n k:ℕ} {q:List ℕ} (hq:q.length=n) :
 k∈Qn q↔1≤ k∧k≤ n∧Qj (q.take k ++ n :: q.drop k):=by
 unfold Qn
 rw [List.mem_filter,List.mem_map,decide_eq_true_eq,hq]
 constructor
 · rintro ⟨⟨i,hi,rfl⟩,hav⟩
   rw [List.mem_range] at hi
   exact ⟨by omega,by omega,hav⟩
 · rintro ⟨hk1,hkn,hav⟩
   exact ⟨⟨k-1,List.mem_range.mpr (by omega),by omega⟩,hav⟩
private lemma Qex (q:List ℕ):(Qn q).Pairwise (·< ·):=by
 unfold Qn
 refine List.Pairwise.filter _ ?_
 exact List.pairwise_lt_range.map (·+1) (fun a b h=>by omega)
private lemma Qhl {l:List ℕ} (hp:l.Pairwise (·< ·))
 {r:ℕ} (hr:r< l.length) :
 (l.filter (fun x=>decide (x≤ l[r]))).length=r+1:=by
 induction l generalizing r with
 | nil=>simp at hr
 | cons a t ih =>
   cases r with
   | zero =>
     have hnil:t.filter (fun x=>decide (x≤ a))=[]:=by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have:=(List.pairwise_cons.mp hp).1 x hx
      simp; omega
     simp [hnil]
   | succ r =>
     have hr':r< t.length:=by simp at hr; omega
     have ha:a≤ t[r]'hr':=((List.pairwise_cons.mp hp).1 (t[r]'hr') (List.getElem_mem hr')).le
     simp only [List.getElem_cons_succ,List.filter_cons,decide_eq_true ha,↓reduceIte,
      List.length_cons]
     congr 1
     exact ih (List.pairwise_cons.mp hp).2 hr'
private lemma Qhd {m:ℕ} {q:List ℕ}
 (hperm:q.Perm (List.range m)) (hm:1≤ m) (hav:Qj q) (hind:Qc8 q)
 {r:ℕ} (hr:r< slots q) :
 let k:=(Qn q)[r]
 slots (q.take k ++ m :: q.drop k)=r+2:=by
 intro k
 have hpr:=(Qc q).mp hperm
 have hlen:q.length=m:=hpr.1
 have hk_mem:k∈Qn q:=List.getElem_mem hr
 obtain ⟨hk1,hkm,hav'⟩:=(Qck hlen).mp hk_mem
 set q':=q.take k ++ m :: q.drop k
 have hperm':q'.Perm (List.range (m+1)):=Qgj hperm
 have hlen':q'.length=m+1:=(Qc q').mp hperm'|>.1
 have htake_k:(q.take k).length=k:=by simp [hlen,hkm]
 have hq'_lt:∀ i< k,q'[i]! = q[i]!:=fun i hi=>by
  rw [Qa (by omega),Qa (by omega)]
  rw [List.getElem_append_left (by omega)]
  simp [List.getElem_take]
 have hq'_k:q'[k]! = m:=by
  rw [Qa (by omega),List.getElem_append_right (by omega)]
  simp [htake_k]
 have hq'_gt:∀ t,k≤ t→ t< m→ q'[t+1]! = q[t]!:=fun t hkt htm=>by
  rw [Qa (by omega),Qa (by omega)]
  rw [List.getElem_append_right (by omega)]
  have hidx:t+1-(q.take k).length=(t-k)+1:=by omega
  have hcongr:∀ {a b:ℕ} (ha:a< (m :: q.drop k).length) (hb:b< (m :: q.drop k).length),
   a=b→ (m :: q.drop k)[a]'ha=(m :: q.drop k)[b]'hb:=fun _ _ h=>by subst h; rfl
  rw [hcongr _ (by simp [hlen]; omega) hidx,List.getElem_cons_succ,List.getElem_drop]
  congr 1; omega
 have hlt_m:∀ i< m,q[i]!< m:=fun i hi=>by
  rw [Qa (by omega)]; exact hpr.2.2 _ (List.getElem_mem _)
 have hc_le:∀ c,1≤ c→ c≤ k →
  (Qj (q'.take c ++ (m+1) :: q'.drop c)↔Qj (q.take c ++ m :: q.drop c)):=by
  intro c hc1 hck
  have h1:=Qg hperm' (by omega) (k:=c)
  have h2:=Qg hperm (by omega) (k:=c)
  rw [h1,h2]
  simp only [hav',hav,true_and]
  constructor
  · intro h i j t hij hjc hct htm ⟨h1,h2⟩
    by_cases htk:t< k
    · apply h i j t hij hjc hct (by omega)
      have hi_eq:=hq'_lt i (by omega)
      have hj_eq:=hq'_lt j (by omega)
      have ht_eq:=hq'_lt t htk
      rw [hi_eq,hj_eq,ht_eq]
      exact ⟨h1,h2⟩
    · apply h i j (t+1) hij hjc (by omega) (by omega)
      have hi_eq:=hq'_lt i (by omega)
      have hj_eq:=hq'_lt j (by omega)
      have ht_eq:=hq'_gt t (by omega) htm
      rw [hi_eq,hj_eq,ht_eq]
      exact ⟨h1,h2⟩
  · intro h i j t hij hjc hct htm1 ⟨h1,h2⟩
    by_cases htk:t< k
    · apply h i j t hij hjc hct (by omega)
      have hi_eq:=hq'_lt i (by omega)
      have hj_eq:=hq'_lt j (by omega)
      have ht_eq:=hq'_lt t htk
      rw [hi_eq] at h1
      rw [hj_eq] at h2
      rw [ht_eq] at h1 h2
      exact ⟨h1,h2⟩
    · by_cases hteq:t=k
      · subst hteq
        rw [hq'_lt j (by omega),hq'_k] at h2
        have:=hlt_m j (by omega)
        omega
      · apply h i j (t-1) hij hjc (by omega) (by omega)
        have hi_eq:=hq'_lt i (by omega)
        have hj_eq:=hq'_lt j (by omega)
        have ht_eq:=hq'_gt (t-1) (by omega) (by omega)
        rw [show (t-1)+1=t by omega] at ht_eq
        rw [hi_eq] at h1
        rw [hj_eq] at h2
        rw [ht_eq] at h1 h2
        exact ⟨h1,h2⟩
 have hc_gt:∀ c,k< c→ c≤ m→ ¬ Qj (q'.take c ++ (m+1) :: q'.drop c):=by
  intro c hkc hcm hc_av
  rw [Qg hperm' (by omega)] at hc_av
  have hno:=hc_av.2
  have hS:(Finset.Ico (c-1) m).Nonempty:=⟨c-1,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨l_star,hl_mem,hl_max⟩:=Finset.exists_max_image (Finset.Ico (c-1) m) (fun l=>q[l]!) hS
  rw [Finset.mem_Ico] at hl_mem
  by_cases hcase1:∃ i< k,q[i]!< q[l_star]!
  · rcases hcase1 with ⟨i,hik,hilt⟩
    apply hno i k (l_star+1) hik hkc (by omega) (by omega)
    rw [hq'_lt i hik,hq'_k,hq'_gt l_star (by omega) hl_mem.2]
    exact ⟨hilt,hlt_m l_star hl_mem.2⟩
  · push Not at hcase1
    have hcase1':∀ i< k,q[l_star]!< q[i]!:=fun i hik=>by
     have hle:=hcase1 i hik
     have hne:q[l_star]!≠q[i]!:=by
      rw [Qa (by omega),Qa (by omega)]
      intro heq
      have:=hpr.2.1.getElem_inj_iff.mp heq
      omega
     omega
    let T:=(Finset.range (c-1)).filter (fun j=>q[l_star]!< q[j]!)
    have h0T:0∈T:=by
     rw [Finset.mem_filter,Finset.mem_range]
     exact ⟨by omega,hcase1' 0 (by omega)⟩
    set j_star:=T.max' ⟨0,h0T⟩
    have hj_mem:=Finset.max'_mem T ⟨0,h0T⟩
    rw [Finset.mem_filter,Finset.mem_range] at hj_mem
    have hj_max:∀ t,j_star< t→ t< c-1→ q[t]!≤ q[l_star]!:=by
     intro t hjt htc
     by_contra hlt
     push Not at hlt
     have htT:t∈T:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htc,hlt⟩
     have:=Finset.le_max' T t htT
     omega
    have hnot_cut:¬ Qbs q (j_star+1) :=
     hind.2 (j_star+1) (by omega) (by rw [hlen]; omega)
    unfold Qbs at hnot_cut
    push Not at hnot_cut
    rcases hnot_cut with ⟨x,y,hx,hy,hylen,hxy⟩
    rw [hlen] at hylen
    have hxy_lt:q[x]!< q[y]!:=by
     have hne:q[x]!≠q[y]!:=by
      rw [Qa (by omega),Qa (by omega)]
      intro heq
      have:=hpr.2.1.getElem_inj_iff.mp heq
      omega
     omega
    have hy_le:q[y]!≤ q[l_star]!:=by
     by_cases hyc:y< c-1
     · exact hj_max y hy hyc
     · exact hl_max y (Finset.mem_Ico.mpr ⟨by omega,hylen⟩)
    have hx_lt:q[x]!< q[l_star]!:=lt_of_lt_of_le hxy_lt hy_le
    have hj_gt:q[l_star]!< q[j_star]!:=hj_mem.2
    have hx_ne_j:x< j_star:=by
     by_contra hge
     have hxj:x=j_star:=by omega
     rw [hxj] at hx_lt
     omega
    have hkx:k≤ x:=by
     by_contra hxk
     push Not at hxk
     have:=hcase1' x hxk
     omega
    apply hno (x+1) (j_star+1) (l_star+1) (by omega) (by omega) (by omega) (by omega)
    rw [hq'_gt x hkx (by omega),hq'_gt j_star (by omega) (by omega),
     hq'_gt l_star (by omega) hl_mem.2]
    exact ⟨hx_lt,hj_gt⟩
 have hlast:Qj (q'.take (m+1) ++ (m+1) :: q'.drop (m+1)):=by
  have heq:q'.take (m+1) ++ (m+1) :: q'.drop (m+1)=q' ++ [m+1]:=by
   rw [List.take_of_length_le (by omega),List.drop_of_length_le (by omega)]
  rw [heq,Qe9 hperm']
  exact hav'
 unfold slots Qn
 rw [hlen',List.range_succ,List.map_append,List.map_singleton,List.filter_append,
  List.length_append]
 have hlast_f:([m+1].filter (fun c=>decide (Qj (q'.take c ++ (m+1) :: q'.drop c)))).length=1:=by
  simp [hlast]
 rw [hlast_f]
 have hfilt:((List.range m).map (·+1)).filter
  (fun c=>decide (Qj (q'.take c ++ (m+1) :: q'.drop c))) =
  (Qn q).filter (fun c=>decide (c≤ k)):=by
  unfold Qn
  rw [hlen,List.filter_filter]
  apply List.filter_congr
  intro c hc
  rw [List.mem_map] at hc
  rcases hc with ⟨i,hi,rfl⟩
  rw [List.mem_range] at hi
  by_cases hck:i+1≤ k
  · simp only [decide_eq_true hck]
    exact decide_eq_decide.mpr (hc_le (i+1) (by omega) hck)
  · have hklt:k< i+1:=by omega
    simp only [decide_eq_false (by omega:¬ (i+1≤ k))]
    exact decide_eq_false (hc_gt (i+1) hklt (by omega))
 rw [hfilt,Qhl (Qex q) hr]
end SkewAndSlots
section DPAndCount
abbrev Qp (n:ℕ):={l:List ℕ // l.Perm (List.range n)∧Qj l}
abbrev Qf (n:ℕ):={l:List ℕ // l.Perm (List.range n)∧Qj l∧Qc8 l}
private noncomputable def Qi (n:ℕ) (hn:1≤ n) :
 Qp n ≃ Σ m:Fin n,Qp m.1 × Qf (n-m.1) where
 toFun := fun ⟨l,hperm,hav⟩ =>
  let S:=(Finset.range n).filter (Qbs l)
  have h0S:0∈S:=by
   rw [Finset.mem_filter,Finset.mem_range]
   exact ⟨by omega,fun _ _ hi _ _=>by omega⟩
  let m:=S.max' ⟨0,h0S⟩
  have hm_mem:=Finset.max'_mem S ⟨0,h0S⟩
  have hm_lt:m< n:=(Finset.mem_filter.mp hm_mem).1 |> Finset.mem_range.mp
  have hm_cut:Qbs l m:=(Finset.mem_filter.mp hm_mem).2
  have hdec:=Qiw hperm hm_lt.le hm_cut
  have hvals:=Qce hperm hm_lt.le hm_cut
  have hlen:l.length=n:=(Qc l).mp hperm|>.1
  let P:=(l.take m).map (· - (n-m))
  let Q:=l.drop m
  have hPQ_eq:P.map (·+(n-m)) ++ Q=l:=by
   have hmap:P.map (·+(n-m))=l.take m:=by
    rw [List.map_map]
    trans (l.take m).map id
    · apply List.map_congr_left
      intro x hx
      rw [List.mem_take_iff_getElem] at hx
      rcases hx with ⟨i,hi,rfl⟩
      have hi_lt:i< m:=by omega
      have:=hvals.1 i hi_lt
      rw [Qa (by omega)] at this
      dsimp; omega
    · exact List.map_id _
   rw [hmap,List.take_append_drop]
  have hav_pq:Qj P∧Qj Q:=by
   rw [←Qcc hdec.1 hdec.2,hPQ_eq]
   exact hav
  have hind_Q:Qc8 Q:=by
   refine ⟨by simp [Q,hlen]; omega,fun c hc1 hc2=>?_⟩
   simp only [Q,List.length_drop,hlen] at hc2
   intro hcut_Q
   have hmc_cut:Qbs l (m+c):=by
    intro i j himc hmcj hjlen
    by_cases him:i< m
    · exact hm_cut i j him (by omega) hjlen
    · have:=hcut_Q (i-m) (j-m) (by omega) (by omega) (by simp [Q,hlen]; omega)
      have hi_eq:Q[i-m]! = l[i]!:=by
       rw [Qa (by simp [Q,hlen]; omega),Qa hjlen |> fun _=>Qa (by omega)]
       simp [Q]; congr 1; omega
      have hj_eq:Q[j-m]! = l[j]!:=by
       rw [Qa (by simp [Q,hlen]; omega),Qa hjlen]
       simp [Q]; congr 1; omega
      rwa [hi_eq,hj_eq] at this
   have hmem:m+c∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hmc_cut⟩
   have:=Finset.le_max' S (m+c) hmem
   omega
  ⟨⟨m,hm_lt⟩,⟨P,hdec.1,hav_pq.1⟩,⟨Q,hdec.2,hav_pq.2,hind_Q⟩⟩
 invFun:=fun ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,_⟩⟩ =>
  ⟨P.map (·+(n-m.1)) ++ Q,
   by simpa [show m.1+(n-m.1)=n by omega] using Qcb hP hQ,
   (Qcc hP hQ).mpr ⟨hAP,hAQ⟩⟩
 left_inv:=fun ⟨l,hperm,hav⟩=>by
  apply Subtype.ext
  dsimp only
  set S:=(Finset.range n).filter (Qbs l)
  have h0S:0∈S:=by
   rw [Finset.mem_filter,Finset.mem_range]
   exact ⟨by omega,fun _ _ hi _ _=>by omega⟩
  set m:=S.max' ⟨0,h0S⟩
  have hm_mem:=Finset.max'_mem S ⟨0,h0S⟩
  have hm_lt:m< n:=(Finset.mem_filter.mp hm_mem).1 |> Finset.mem_range.mp
  have hm_cut:Qbs l m:=(Finset.mem_filter.mp hm_mem).2
  have hvals:=Qce hperm hm_lt.le hm_cut
  have hlen:l.length=n:=(Qc l).mp hperm|>.1
  have hmap:((l.take m).map (· - (n-m))).map (·+(n-m))=l.take m:=by
   rw [List.map_map]
   trans (l.take m).map id
   · apply List.map_congr_left
     intro x hx
     rw [List.mem_take_iff_getElem] at hx
     rcases hx with ⟨i,hi,rfl⟩
     have:=hvals.1 i (by omega)
     rw [Qa (by omega)] at this
     dsimp; omega
   · exact List.map_id _
  rw [hmap,List.take_append_drop]
 right_inv:=fun ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hind_Q⟩⟩=>by
  set L:=P.map (·+(n-m.1)) ++ Q
  have hPr:=(Qc P).mp hP
  have hQr:=(Qc Q).mp hQ
  have hlenL:L.length=n:=by simp [L,hPr.1,hQr.1]
  set S:=(Finset.range n).filter (Qbs L)
  have hmS:m.1∈S:=by
   rw [Finset.mem_filter,Finset.mem_range]
   exact ⟨m.isLt,Qga hP hQ⟩
  have h0S:0∈S:=by
   rw [Finset.mem_filter,Finset.mem_range]
   exact ⟨by omega,fun _ _ hi _ _=>by omega⟩
  have hmax_le:S.max' ⟨0,h0S⟩≤ m.1:=by
   apply Finset.max'_le
   intro c hc
   rw [Finset.mem_filter,Finset.mem_range] at hc
   by_contra hlt
   push Not at hlt
   have hcut_Q:Qbs Q (c-m.1):=by
    intro i j hi hj hjlen
    have:=hc.2 (m.1+i) (m.1+j) (by omega) (by omega) (by rw [hlenL]; rw [hQr.1] at hjlen; omega)
    have hi_eq:L[m.1+i]! = Q[i]!:=by
     rw [Qa (by rw [hlenL,hQr.1] at *; omega),Qa (by omega)]
     simp [L,hPr.1]
    have hj_eq:L[m.1+j]! = Q[j]!:=by
     rw [Qa (by rw [hlenL,hQr.1] at *; omega),Qa (by omega)]
     simp [L,hPr.1]
    rwa [hi_eq,hj_eq] at this
   exact hind_Q.2 (c-m.1) (by omega) (by rw [hQr.1]; omega) hcut_Q
  have hmax_eq:S.max' ⟨0,h0S⟩=m.1:=le_antisymm hmax_le (Finset.le_max' S m.1 hmS)
  have hm_fin:(⟨S.max' ⟨0,h0S⟩,(Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S ⟨0,h0S⟩)).1)⟩:Fin n)=m :=
   Fin.ext hmax_eq
  dsimp only
  refine Sigma.ext hm_fin ?_
  have hPL:(P.map (·+(n-m.1))).length=m.1:=by simp [hPr.1]
  have htakeL:L.take m.1=P.map (·+(n-m.1)):=by
   rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  have hdropL:L.drop m.1=Q:=by
   rw [List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega),List.nil_append]
  have hP_eq:((L.take m.1).map (· - (n-m.1)))=P:=by
   rw [htakeL,List.map_map]
   trans P.map id
   · apply List.map_congr_left
     intro x _; dsimp; omega
   · exact List.map_id P
  have hpair_eq:∀ (m':Fin n) (hm':m'=m)
   (a:Qp m'.1 × Qf (n-m'.1)) (b:Qp m.1 × Qf (n-m.1)),
   a.1.1=b.1.1→ a.2.1=b.2.1→ HEq a b:=by
   intro m' hm' a b ha hb
   subst hm'
   rw [heq_iff_eq]
   exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  exact hpair_eq _ hm_fin _ _
   (by change List.map (· - (n-S.max' ⟨0,h0S⟩)) (List.take (S.max' ⟨0,h0S⟩) L)=P
       rw [hmax_eq]; exact hP_eq)
   (by change List.drop (S.max' ⟨0,h0S⟩) L=Q
       rw [hmax_eq]; exact hdropL)
private lemma Qph {n:ℕ} (q:Qf n):0< slots q.1:=by
 have hpr:=(Qc q.1).mp q.2.1
 have hmem:n∈Qn q.1:=by
  rw [Qck hpr.1]
  have h1n:1≤ n:=by rw [←hpr.1]; exact q.2.2.2.1
  refine ⟨h1n,le_rfl,?_⟩
  have heq:q.1.take n ++ n :: q.1.drop n=q.1 ++ [n]:=by
   rw [List.take_of_length_le (by omega),List.drop_of_length_le (by omega)]
  rw [heq]
  exact (Qe9 q.2.1).mpr q.2.2.1
 exact List.length_pos_of_mem hmem
def Qu (r k:ℕ) (P Q:List ℕ):List ℕ :=
 P.map (·+r) ++ (Q.take k ++ (P.length+r) :: Q.drop k)
private lemma Qd3 {m r k:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r)) :
 (Qu r k P Q).Perm (List.range (m+r+1)):=by
 have hPr:=(Qc P).mp hP
 unfold Qu
 rw [hPr.1]
 have hQins:(Q.take k ++ (m+r) :: Q.drop k).Perm ((m+r) :: Q):=by
  refine List.perm_middle.trans ?_
  rw [List.take_append_drop]
 have hL:(P.map (·+r) ++ (Q.take k ++ (m+r) :: Q.drop k)).Perm
  (P.map (·+r) ++ ((m+r) :: Q)):=List.Perm.append_left _ hQins
 refine hL.trans ?_
 have hL2:(P.map (·+r) ++ ((m+r) :: Q)).Perm ((m+r) :: (P.map (·+r) ++ Q)) :=
  List.perm_middle
 refine hL2.trans ?_
 rw [List.range_succ]
 exact ((List.Perm.cons (m+r) (Qcb hP hQ)).trans
  (by simpa using List.perm_append_comm (l₁:=[m+r]) (l₂:=List.range (m+r))))
private lemma Qba {m r k:ℕ} {P Q:List ℕ} (hP:P.length=m)
 {i:ℕ} (hi:i< m):(Qu r k P Q)[i]! = P[i]!+r:=by
 have hPL:(P.map (·+r)).length=m:=by simp [hP]
 have hiL:i< (Qu r k P Q).length:=by simp [Qu,hP]; omega
 rw [Qa hiL,Qa (by omega)]
 have hiL':i< (P.map (·+r) ++ (Q.take k ++ (P.length+r) :: Q.drop k)).length:=hiL
 change (P.map (·+r) ++ (Q.take k ++ (P.length+r) :: Q.drop k))[i]'hiL'=P[i]+r
 rw [List.getElem_append_left (by omega),List.getElem_map]
private lemma Qs {m r k:ℕ} {P Q:List ℕ}
 (hP:P.length=m) (hQ:Q.Perm (List.range r)) (hk:k≤ r) {u:ℕ} (hu:u< r+1) :
 (Qu r k P Q)[m+u]! =
   if (Q.take k ++ r :: Q.drop k)[u]! = r then m+r else (Q.take k ++ r :: Q.drop k)[u]!:=by
 have hQr:=(Qc Q).mp hQ
 have hPL:(P.map (·+r)).length=m:=by simp [hP]
 have hQlen:(Q.take k ++ (m+r) :: Q.drop k).length=r+1:=by
  simp [List.length_take,List.length_drop,hQr.1]; omega
 have hQ'len:(Q.take k ++ r :: Q.drop k).length=r+1:=by
  simp [List.length_take,List.length_drop,hQr.1]; omega
 have htake:(Q.take k).length=k:=by simp [hQr.1,hk]
 have hmuL:m+u< (Qu r k P Q).length:=by simp [Qu,hPL]; omega
 rw [Qa hmuL]
 have hmuL':m+u< (P.map (·+r) ++ (Q.take k ++ (P.length+r) :: Q.drop k)).length:=hmuL
 change (P.map (·+r) ++ (Q.take k ++ (P.length+r) :: Q.drop k))[m+u]'hmuL'=_
 rw [List.getElem_append_right (by omega)]
 simp only [hPL,hP,Nat.add_sub_cancel_left]
 rcases Nat.lt_trichotomy u k with huk | rfl | huk
 · have h1:(Q.take k ++ (m+r) :: Q.drop k)[u]'(by omega)=Q[u]'(by omega):=by
    rw [List.getElem_append_left (by omega),List.getElem_take]
   have h2:(Q.take k ++ r :: Q.drop k)[u]! = Q[u]'(by omega):=by
    rw [Qa (by omega),List.getElem_append_left (by omega),List.getElem_take]
   have hlt:=hQr.2.2 _ (List.getElem_mem (by omega:u< Q.length))
   rw [h1,h2,if_neg (by omega)]
 · have h1:(Q.take u ++ (m+r) :: Q.drop u)[u]'(by omega)=m+r:=by
    rw [List.getElem_append_right (by omega)]; simp [hQr.1,hk]
   have h2:(Q.take u ++ r :: Q.drop u)[u]! = r:=by
    rw [Qa (by omega),List.getElem_append_right (by omega)]; simp [hQr.1,hk]
   rw [h1,h2,if_pos rfl]
 · have hge:(Q.take k).length≤ u:=by omega
   have h1:(Q.take k ++ (m+r) :: Q.drop k)[u]'(by omega)=Q[u-1]'(by omega):=by
    rw [List.getElem_append_right hge]
    have hsub:u-(Q.take k).length=(u-1-k)+1:=by omega
    have hc:((m+r) :: Q.drop k)[u-(Q.take k).length]'(by simp [List.length_drop,hQr.1]; omega) =
     ((m+r) :: Q.drop k)[(u-1-k)+1]'(by simp [List.length_drop,hQr.1]; omega):=by congr 1
    rw [hc,List.getElem_cons_succ,List.getElem_drop]
    congr 1; omega
   have h2:(Q.take k ++ r :: Q.drop k)[u]! = Q[u-1]'(by omega):=by
    rw [Qa (by omega),List.getElem_append_right hge]
    have hsub:u-(Q.take k).length=(u-1-k)+1:=by omega
    have hc:(r :: Q.drop k)[u-(Q.take k).length]'(by simp [List.length_drop,hQr.1]; omega) =
     (r :: Q.drop k)[(u-1-k)+1]'(by simp [List.length_drop,hQr.1]; omega):=by congr 1
    rw [hc,List.getElem_cons_succ,List.getElem_drop]
    congr 1; omega
   have hlt:=hQr.2.2 _ (List.getElem_mem (by omega:u-1< Q.length))
   rw [h1,h2,if_neg (by omega)]
private lemma Qeu {m r k:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r))
 (hk1:1≤ k) (hkr:k≤ r) (hind:Qc8 Q) :
 Qc8 (Qu r k P Q):=by
 have hPr:=(Qc P).mp hP
 have hQr:=(Qc Q).mp hQ
 set L:=Qu r k P Q
 have hlenQ':(Q.take k ++ r :: Q.drop k).length=r+1:=by
  simp [List.length_take,List.length_drop,hQr.1]; omega
 have hlenL:L.length=m+r+1:=by
  simp [L,Qu,hPr.1,List.length_take,List.length_drop,hQr.1]; omega
 have hmax_pos:L[m+k]! = m+r:=by
  have hr:=Qs hPr.1 hQ hkr (u:=k) (by omega)
  have hqk:(Q.take k ++ r :: Q.drop k)[k]! = r:=by
   rw [Qa (by omega),List.getElem_append_right (by simp [hQr.1])]
   simp [hQr.1,hkr]
  rw [hqk,if_pos rfl] at hr
  exact hr
 have hlt_max:∀ i< m+r+1,i≠m+k→ L[i]!< m+r:=by
  intro i hi hne
  have hprL:=(Qc L).mp (Qd3 hP hQ)
  have hmkL:m+k< L.length:=by omega
  have hle:L[i]!≤ m+r:=by
   have:=hprL.2.2 _ (List.getElem_mem (by omega:i< L.length))
   rw [Qa (by omega)]; omega
  have hne_val:L[i]!≠m+r:=by
   rw [Qa (by omega),← hmax_pos,Qa hmkL]
   intro heq
   exact hne (hprL.2.1.getElem_inj_iff.mp heq)
  omega
 refine ⟨by omega,fun c hc1 hc2 hcut=>?_⟩
 rw [hlenL] at hc2
 by_cases hcmk:c≤ m+k
 · have hlt:=hcut 0 (m+k) hc1 hcmk (by omega)
   rw [hmax_pos] at hlt
   have:=hlt_max 0 (by omega) (by omega)
   omega
 · have hmc:m+k< c:=by omega
   set d:=c-m-1
   have hd1:0< d:=by omega
   have hdr:d< r:=by omega
   have hnot:=hind.2 d hd1 (by rw [hQr.1]; exact hdr)
   unfold Qbs at hnot
   push Not at hnot
   rcases hnot with ⟨x,y,hxd,hdy,hyq,hxy⟩
   rw [hQr.1] at hyq
   have hQlt:Q[x]!< Q[y]!:=by
    have hne:Q[x]!≠Q[y]!:=by
     rw [Qa (by omega),Qa (by omega)]
     intro heq; have:=hQr.2.1.getElem_inj_iff.mp heq; omega
    omega
   have hQins_get_gt:∀ z,k≤ z→ z< r→ (Q.take k ++ r :: Q.drop k)[z+1]! = Q[z]!:=by
    intro z hzk hzr
    rw [Qa (by omega),Qa (by omega)]
    have htake:(Q.take k).length=k:=by simp [hQr.1,hkr]
    rw [List.getElem_append_right (by omega)]
    have hc:(r :: Q.drop k)[z+1-(Q.take k).length]'(by simp [List.length_drop,hQr.1]; omega) =
     (r :: Q.drop k)[(z-k)+1]'(by simp [List.length_drop,hQr.1]; omega):=by congr 1; omega
    rw [hc,List.getElem_cons_succ,List.getElem_drop]
    congr 1; omega
   have hQins_get_lt:∀ z,z< k→ (Q.take k ++ r :: Q.drop k)[z]! = Q[z]!:=by
    intro z hzk
    rw [Qa (by omega),Qa (by omega)]
    rw [List.getElem_append_left (by simp [hQr.1]; omega),List.getElem_take]
   have hy_eq:L[m+y+1]! = Q[y]!:=by
    have hr:=Qs hPr.1 hQ hkr (u:=y+1) (by omega)
    rw [hQins_get_gt y (by omega) hyq] at hr
    have hylt:Q[y]!< r:=by rw [Qa (by omega)]; exact hQr.2.2 _ (List.getElem_mem _)
    rw [if_neg (by omega)] at hr
    simpa [Nat.add_assoc] using hr
   by_cases hxk:x< k
   · have hx_eq:L[m+x]! = Q[x]!:=by
      have hr:=Qs hPr.1 hQ hkr (u:=x) (by omega)
      rw [hQins_get_lt x hxk] at hr
      have hxlt:Q[x]!< r:=by rw [Qa (by omega)]; exact hQr.2.2 _ (List.getElem_mem _)
      rw [if_neg (by omega)] at hr
      exact hr
     have hcut_lt:=hcut (m+x) (m+y+1) (by omega) (by omega) (by omega)
     rw [hx_eq,hy_eq] at hcut_lt
     omega
   · have hx_eq:L[m+x+1]! = Q[x]!:=by
      have hr:=Qs hPr.1 hQ hkr (u:=x+1) (by omega)
      rw [hQins_get_gt x (by omega) (by omega)] at hr
      have hxlt:Q[x]!< r:=by rw [Qa (by omega)]; exact hQr.2.2 _ (List.getElem_mem _)
      rw [if_neg (by omega)] at hr
      simpa [Nat.add_assoc] using hr
     have hcut_lt:=hcut (m+x+1) (m+y+1) (by omega) (by omega) (by omega)
     rw [hx_eq,hy_eq] at hcut_lt
     omega
private lemma Qcv {m r k:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r)) (hk:k≤ r) :
 Qj (Qu r k P Q) ↔
  Qj P∧Qj (Q.take k ++ r :: Q.drop k):=by
 have hPr:=(Qc P).mp hP
 have hQr:=(Qc Q).mp hQ
 set L0:=P.map (·+r) ++ Q
 have hPL:(P.map (·+r)).length=m:=by simp [hPr.1]
 have hL_eq:Qu r k P Q=L0.take (m+k) ++ (m+r) :: L0.drop (m+k):=by
  unfold Qu L0
  rw [List.take_append,List.drop_append]
  simp only [hPL,hPr.1]
  conv_rhs =>
   rw [List.take_of_length_le (by simp [hPL]),List.drop_of_length_le (by simp [hPL]),
    List.nil_append]
  simp only [Nat.add_sub_cancel_left,List.append_assoc]
 have hperm0:=Qcb hP hQ
 have hget0_left:∀ i< m,L0[i]! = P[i]!+r:=fun i hi=>by
  rw [Qa (by simp [L0,hPL,hQr.1]; omega),Qa (by omega)]
  dsimp only [L0]
  rw [List.getElem_append_left (by omega),List.getElem_map]
 have hget0_right:∀ j< r,L0[m+j]! = Q[j]!:=fun j hj=>by
  rw [Qa (by simp [L0,hPL,hQr.1]; omega),Qa (by omega)]
  simp [L0,hPr.1]
 have hQlt:∀ j< r,Q[j]!< r:=fun j hj=>by
  rw [Qa (by omega)]
  exact hQr.2.2 _ (List.getElem_mem _)
 rw [hL_eq,Qg hperm0 (by omega),
  Qcc hP hQ,Qg hQ hk]
 constructor
 · rintro ⟨⟨hAP,hAQ⟩,hno⟩
   refine ⟨hAP,hAQ,fun i j t hij hjk hkt htr ⟨h1,h2⟩=>?_⟩
   apply hno (m+i) (m+j) (m+t) (by omega) (by omega) (by omega) (by omega)
   rw [hget0_right i (by omega),hget0_right j (by omega),hget0_right t htr]
   exact ⟨h1,h2⟩
 · rintro ⟨hAP,hAQ,hno⟩
   refine ⟨⟨hAP,hAQ⟩,fun i j t hij hjk hkt htmr ⟨h1,h2⟩=>?_⟩
   by_cases him:i< m
   · have hri:r≤ L0[i]!:=by rw [hget0_left i him]; omega
     have htr:L0[t]!< r:=by
      have:=hget0_right (t-m) (by omega)
      rw [show m+(t-m)=t by omega] at this
      rw [this]
      exact hQlt (t-m) (by omega)
     dsimp only [L0] at hri htr
     omega
   · apply hno (i-m) (j-m) (t-m) (by omega) (by omega) (by omega) (by omega)
     have hi':=hget0_right (i-m) (by omega)
     have hj':=hget0_right (j-m) (by omega)
     have ht':=hget0_right (t-m) (by omega)
     rw [show m+(i-m)=i by omega] at hi'
     rw [show m+(j-m)=j by omega] at hj'
     rw [show m+(t-m)=t by omega] at ht'
     dsimp only [L0] at hi' hj' ht'
     rw [hi'] at h1
     rw [ht'] at h1 h2
     rw [hj'] at h2
     exact ⟨h1,h2⟩
private lemma Qjq {m r k:ℕ} {P Q:List ℕ}
 (hP:P.Perm (List.range m)) (hQ:Q.Perm (List.range r))
 (hAP:Qj P) (hAQins:Qj (Q.take k ++ r :: Q.drop k)) (hk:k≤ r) :
 slots (Qu r k P Q)=slots P+slots (Q.take k ++ r :: Q.drop k):=by
 have hPr:=(Qc P).mp hP
 have hQr:=(Qc Q).mp hQ
 set Q':=Q.take k ++ r :: Q.drop k
 have hpermQ':Q'.Perm (List.range (r+1)):=Qgj hQ
 have hlenQ':Q'.length=r+1:=(Qc Q').mp hpermQ'|>.1
 set L:=Qu r k P Q
 have hpermL:L.Perm (List.range (m+(r+1))):=by
  rw [←Nat.add_assoc]; exact Qd3 hP hQ
 have hlenL:L.length=m+(r+1):=(Qc L).mp hpermL|>.1
 have hAL:Qj L:=(Qcv hP hQ hk).mpr ⟨hAP,hAQins⟩
 have hPlt:∀ i< m,P[i]!< m:=fun i hi=>by
  rw [Qa (by omega)]; exact hPr.2.2 _ (List.getElem_mem _)
 have hQ'le:∀ u< r+1,Q'[u]!≤ r:=fun u hu=>by
  have hpr:=(Qc Q').mp hpermQ'
  rw [Qa (by omega)]
  have:=hpr.2.2 _ (List.getElem_mem (by omega:u< Q'.length))
  omega
 have hval : Qn L=Qn P ++ (Qn Q').map (·+m):=by
  unfold Qn
  rw [hlenL,List.range_add,List.map_append,List.filter_append]
  congr 1
  · conv_rhs=>rw [hPr.1]
    apply List.filter_congr
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨i,hi,rfl⟩
    rw [List.mem_range] at hi
    have h1:=Qg hpermL (k:=i+1) (by omega)
    have h2:=Qg hP (k:=i+1) (by omega)
    have hiff:Qj (L.take (i+1) ++ (m+(r+1)) :: L.drop (i+1)) ↔
     Qj (P.take (i+1) ++ m :: P.drop (i+1)):=by
     rw [h1,h2]
     simp only [hAL,hAP,true_and]
     constructor
     · intro h x y t hxy hyi hit htm ⟨hxt,hty⟩
       apply h x y t hxy hyi hit (by omega)
       have hx_eq:=Qba (r:=r) (k:=k) (Q:=Q) hPr.1 (by omega:x< m)
       have hy_eq:=Qba (r:=r) (k:=k) (Q:=Q) hPr.1 (by omega:y< m)
       have ht_eq:=Qba (r:=r) (k:=k) (Q:=Q) hPr.1 htm
       rw [hx_eq,hy_eq,ht_eq]
       omega
     · intro h x y t hxy hyi hit htmr ⟨hxt,hty⟩
       by_cases htm:t< m
       · apply h x y t hxy hyi hit htm
         have hx_eq:=Qba (r:=r) (k:=k) (Q:=Q) hPr.1 (by omega:x< m)
         have hy_eq:=Qba (r:=r) (k:=k) (Q:=Q) hPr.1 (by omega:y< m)
         have ht_eq:=Qba (r:=r) (k:=k) (Q:=Q) hPr.1 htm
         rw [hx_eq] at hxt
         rw [ht_eq] at hxt hty
         rw [hy_eq] at hty
         omega
       · have hLx:r≤ L[x]!∧L[x]!< m+r:=by
          rw [Qba hPr.1 (by omega)]
          have:=hPlt x (by omega); omega
         have hLy:L[y]!< m+r:=by
          rw [Qba hPr.1 (by omega)]
          have:=hPlt y (by omega); omega
         have hLt:L[t]!< r∨L[t]! = m+r:=by
          have hr:=Qs hPr.1 hQ hk (u:=t-m) (by omega)
          rw [show m+(t-m)=t by omega] at hr
          rw [hr]
          split_ifs with heq
          · right; rfl
          · left; have:=hQ'le (t-m) (by omega); dsimp only [Q'] at this; omega
         omega
    exact decide_eq_decide.mpr hiff
  · rw [List.map_map]
    have hleft_comm:(List.range (r+1)).map ((fun x=>x+1)∘(fun y=>m+y)) =
     ((List.range (r+1)).map (·+1)).map (·+m):=by
     rw [List.map_map]; congr 1; funext x; dsimp; omega
    rw [hleft_comm,List.filter_map]
    conv_rhs=>rw [hlenQ']
    congr 1
    apply List.filter_congr
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨i,hi,rfl⟩
    rw [List.mem_range] at hi
    have h1:=Qg hpermL (k:=i+1+m) (by omega)
    have h2:=Qg hpermQ' (k:=i+1) (by omega)
    have hiff : Qj (L.take (i+1+m) ++ (m+(r+1)) :: L.drop (i+1+m)) ↔
     Qj (Q'.take (i+1) ++ (r+1) :: Q'.drop (i+1)):=by
     rw [h1,h2]
     simp only [hAL,hAQins,true_and]
     constructor
     · intro h x y t hxy hyi hit htr ⟨hxt,hty⟩
       apply h (m+x) (m+y) (m+t) (by omega) (by omega) (by omega) (by omega)
       rw [Qs hPr.1 hQ hk (by omega),
        Qs hPr.1 hQ hk (by omega),
        Qs hPr.1 hQ hk (by omega)]
       have hxle:=hQ'le x (by omega)
       have hyle:=hQ'le y (by omega)
       have htle:=hQ'le t (by omega)
       dsimp only [Q'] at hxle hyle htle hxt hty
       split_ifs<;> omega
     · intro h x y t hxy hyi hit htmr ⟨hxt,hty⟩
       by_cases hym:y< m
       · have hLx:r≤ L[x]!∧L[x]!< m+r:=by
          rw [Qba hPr.1 (by omega)]
          have:=hPlt x (by omega); omega
         have hLy:L[y]!< m+r:=by
          rw [Qba hPr.1 hym]
          have:=hPlt y hym; omega
         have hLt:L[t]!< r∨L[t]! = m+r:=by
          have hr:=Qs hPr.1 hQ hk (u:=t-m) (by omega)
          rw [show m+(t-m)=t by omega] at hr
          rw [hr]
          split_ifs
          · right; rfl
          · left; have:=hQ'le (t-m) (by omega); dsimp only [Q'] at this; omega
         omega
       · by_cases hxm:x< m
         · have hLx:r≤ L[x]!∧L[x]!< m+r:=by
            rw [Qba hPr.1 hxm]
            have:=hPlt x hxm; omega
           have hLy_bnd:L[y]!< r∨L[y]! = m+r:=by
            have hr:=Qs hPr.1 hQ hk (u:=y-m) (by omega)
            rw [show m+(y-m)=y by omega] at hr
            rw [hr]
            split_ifs
            · right; rfl
            · left; have:=hQ'le (y-m) (by omega); dsimp only [Q'] at this; omega
           have hLt_bnd:L[t]!< r∨L[t]! = m+r:=by
            have hr:=Qs hPr.1 hQ hk (u:=t-m) (by omega)
            rw [show m+(t-m)=t by omega] at hr
            rw [hr]
            split_ifs
            · right; rfl
            · left; have:=hQ'le (t-m) (by omega); dsimp only [Q'] at this; omega
           have hprL:=(Qc L).mp hpermL
           have hLle:L[t]!≤ m+r:=by
            rw [Qa (by omega)]
            have:=hprL.2.2 _ (List.getElem_mem (by omega:t< L.length))
            omega
           have hLyt_ne:L[y]!≠L[t]!:=by
            rw [Qa (by omega),Qa (by omega)]
            intro heq; have:=hprL.2.1.getElem_inj_iff.mp heq; omega
           rcases hLy_bnd with h1' | h1'<;> rcases hLt_bnd with h2' | h2'<;> omega
         · apply h (x-m) (y-m) (t-m) (by omega) (by omega) (by omega) (by omega)
           have hx':=Qs hPr.1 hQ hk (u:=x-m) (by omega)
           have hy':=Qs hPr.1 hQ hk (u:=y-m) (by omega)
           have ht':=Qs hPr.1 hQ hk (u:=t-m) (by omega)
           rw [show m+(x-m)=x by omega] at hx'
           rw [show m+(y-m)=y by omega] at hy'
           rw [show m+(t-m)=t by omega] at ht'
           rw [hx'] at hxt
           rw [ht'] at hxt hty
           rw [hy'] at hty
           have hxle:=hQ'le (x-m) (by omega)
           have hyle:=hQ'le (y-m) (by omega)
           have htle:=hQ'le (t-m) (by omega)
           dsimp only [Q'] at hxle hyle htle ⊢
           split_ifs at hxt hty<;> omega
    exact decide_eq_decide.mpr hiff
 simp [slots,hval]
private lemma Qee (l:List ℕ):slots l≤ l.length:=by
 unfold slots Qn
 exact (List.length_filter_le _ _).trans (by simp)
private lemma Qgl (n:ℕ):Finite {l:List ℕ // l.Perm (List.range n)}:=by
 refine Finite.of_injective (fun x:{l:List ℕ // l.Perm (List.range n)} =>
  (⟨x.1, List.mem_toFinset.mpr (List.mem_permutations.mpr x.2)⟩ :
    (List.range n).permutations.toFinset)) (fun x y h=>Subtype.ext (Subtype.mk.inj h))
instance (n:ℕ):Finite (Qp n):=by
 have:=Qgl n
 exact Finite.of_injective (fun x:Qp n=>(⟨x.1,x.2.1⟩:{l:List ℕ // l.Perm (List.range n)}))
  (fun x y h=>Subtype.ext (Subtype.mk.inj h))
instance (n:ℕ):Finite (Qf n):=by
 have:=Qgl n
 exact Finite.of_injective (fun x:Qf n=>(⟨x.1,x.2.1⟩:{l:List ℕ // l.Perm (List.range n)}))
  (fun x y h=>Subtype.ext (Subtype.mk.inj h))
private lemma Qel {n:ℕ} (hn:1≤ n) (q:Qf n) :
 ∃ i,i< q.1.length∧q.1[i]! = n-1:=by
 have hmem:n-1∈q.1:=q.2.1.symm.subset (List.mem_range.mpr (by omega))
 rcases List.mem_iff_getElem.mp hmem with ⟨i,hi,hval⟩
 exact ⟨i,hi,by rw [Qa hi]; exact hval⟩
private noncomputable def Qw {n:ℕ} (hn:1≤ n) (q:Qf n):ℕ :=
 Nat.find (Qel hn q)
private lemma Qcu {n:ℕ} (hn:2≤ n) (q:Qf n) :
 let pos:=Qw (by omega) q
 pos< q.1.length∧q.1[pos]! = n-1∧1≤ pos:=by
 have hspec:=Nat.find_spec (Qel (by omega) q)
 refine ⟨hspec.1,hspec.2,?_⟩
 by_contra h0
 have hpos0:Qw (by omega) q=0:=by omega
 have hpr:=(Qc q.1).mp q.2.1
 apply q.2.2.2.2 1 (by omega) (by rw [hpr.1]; omega)
 intro i j hi1 h1j hjlen
 have hi0:i=0:=by omega
 subst hi0
 have h0eq:q.1[0]! = n-1:=by rw [←hpos0]; exact hspec.2
 have hj_le:q.1[j]!≤ n-1:=by
  rw [Qa hjlen]
  have:=hpr.2.2 _ (List.getElem_mem hjlen)
  omega
 have hj_ne:q.1[j]!≠q.1[0]!:=by
  rw [Qa hjlen,Qa (by omega)]
  intro heq
  have:=hpr.2.1.getElem_inj_iff.mp heq
  omega
 omega
private lemma Qgk {α:Type*} {l:List α} {i:ℕ} (hi:i< l.length) :
 l.drop i=l[i]'hi :: l.drop (i+1):=by
 apply List.ext_getElem
 · simp [List.length_drop]
 · intro j hj1 hj2
   rcases j with _ | j
   · simp
   · simp [List.getElem_drop]
private lemma Qd1 {n:ℕ} (hn:1≤ n) (x:Qp n) :
 let dec:=Qi n hn x
 dec.2.1.1.map (·+(n-dec.1.1)) ++ dec.2.2.1=x.1:=by
 have h:=congrArg Subtype.val ((Qi n hn).left_inv x)
 rcases hd:Qi n hn x with ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hindQ⟩⟩
 change ((Qi n hn).symm (Qi n hn x)).1=x.1 at h
 rw [hd] at h
 exact h
private noncomputable def Qq {n:ℕ} (hn:2≤ n) (q:Qf n):Qp (n-1) :=
 let pos:=Qw (by omega) q
 let l':=q.1.take pos ++ q.1.drop (pos+1)
 have hspec:=Qcu hn q
 have hpr:=(Qc q.1).mp q.2.1
 have htake_pos:(q.1.take pos).length=pos:=by simp [hpr.1]; omega
 have hl_eq_ins:q.1=l'.take pos ++ (n-1) :: l'.drop pos:=by
  have h1:l'.take pos=q.1.take pos:=by
   dsimp only [l']
   rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  have h2:l'.drop pos=q.1.drop (pos+1):=by
   dsimp only [l']
   rw [List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega),
    List.nil_append]
  rw [h1,h2]
  have hpos_val:q.1[pos]'hspec.1=n-1:=by
   have:=hspec.2.1; rwa [Qa hspec.1] at this
  conv_lhs=>rw [←List.take_append_drop pos q.1]
  congr 1
  rw [←hpos_val,Qgk hspec.1]
 have hperm_l':l'.Perm (List.range (n-1)):=by
  have hcons:((n-1) :: l').Perm ((n-1) :: List.range (n-1)):=by
   have hp1:((n-1) :: l').Perm q.1:=by
    conv_rhs=>rw [hl_eq_ins]
    have hmid:(l'.take pos ++ (n-1) :: l'.drop pos).Perm ((n-1) :: (l'.take pos ++ l'.drop pos)) :=
     List.perm_middle
    have heq_s:(n-1) :: (l'.take pos ++ l'.drop pos)=(n-1) :: l':=by
     rw [List.take_append_drop pos l']
    exact (heq_s ▸ hmid).symm
   have hp2:(List.range n).Perm ((n-1) :: List.range (n-1)):=by
    rw [show n=(n-1)+1 by omega,List.range_succ]
    exact List.perm_append_comm
   exact hp1.trans (q.2.1.trans hp2)
  exact (List.perm_cons (n-1)).mp hcons
 have hlen_l':l'.length=n-1:=(Qc l').mp hperm_l'|>.1
 have hpos_lt:pos< n:=by
  rw [←hpr.1]; exact (Nat.find_spec (Qel (by omega) q)).1
 have hpos_le:pos≤ n-1:=by omega
 have hav_l':Qj l' :=
  ((Qg hperm_l' (k:=pos) hpos_le).mp
    (by rw [←hl_eq_ins]; exact q.2.2.1)).1
 ⟨l',hperm_l',hav_l'⟩
private lemma Qfk {n:ℕ} (hn:2≤ n) (q:Qf n) :
 let pos:=Qw (by omega) q
 let l':=(Qq hn q).1
 q.1=l'.take pos ++ (n-1) :: l'.drop pos:=by
 have hspec:=Qcu hn q
 have hpr:=(Qc q.1).mp q.2.1
 have htake_pos:(q.1.take (Qw (by omega) q)).length=Qw (by omega) q:=by
  simp [hpr.1]; omega
 dsimp only [Qq]
 have h1:(q.1.take (Qw (by omega) q) ++ q.1.drop (Qw (by omega) q+1)).take
  (Qw (by omega) q)=q.1.take (Qw (by omega) q):=by
  rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
 have h2:(q.1.take (Qw (by omega) q) ++ q.1.drop (Qw (by omega) q+1)).drop
  (Qw (by omega) q)=q.1.drop (Qw (by omega) q+1):=by
  rw [List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega),
   List.nil_append]
 rw [h1,h2]
 have hpos_val:q.1[Qw (by omega) q]'hspec.1=n-1:=by
  have:=hspec.2.1; rwa [Qa hspec.1] at this
 conv_lhs=>rw [←List.take_append_drop (Qw (by omega) q) q.1]
 congr 1
 rw [←hpos_val,Qgk hspec.1]
private lemma Qgd {n:ℕ} (hn:2≤ n) (q:Qf n) :
 (Qi (n-1) (by omega) (Qq hn q)).1.1 <
   Qw (by omega) q:=by
 set pos:=Qw (by omega) q
 set l':=(Qq hn q).1
 have hperm_l':l'.Perm (List.range (n-1)):=(Qq hn q).2.1
 have hlen_l':l'.length=n-1:=(Qc l').mp hperm_l'|>.1
 have hl_eq_ins:q.1=l'.take pos ++ (n-1) :: l'.drop pos:=Qfk hn q
 have hspec:=Qcu hn q
 dsimp only at hspec
 have hqlen:q.1.length=n:=(Qc q.1).mp q.2.1|>.1
 have hpos_le:pos≤ n-1:=by omega
 set dec:=Qi (n-1) (by omega) (Qq hn q)
 set m:=dec.1
 set P:=dec.2.1
 set Q:=dec.2.2
 have hl'_dec:P.1.map (·+(n-1-m.1)) ++ Q.1=l' :=
  Qd1 (by omega) (Qq hn q)
 have hP_vals:=Qce hperm_l' (c:=m.1) (by omega) (by
  rw [←hl'_dec]; exact Qga P.2.1 Q.2.1)
 by_contra hle
 push Not at hle
 apply q.2.2.2.2 (m.1+1) (by omega) (by rw [hqlen]; omega)
 intro i j him1 hm1j hjlen
 have hlen_ins:(l'.take pos ++ (n-1) :: l'.drop pos).length=n:=by
  simp [List.length_take,List.length_drop,hlen_l']; omega
 have htake':(l'.take pos).length=pos:=by simp [hlen_l']; omega
 have hl'i:q.1[i]! = if i< pos then l'[i]! else if i=pos then n-1 else l'[i-1]!:=by
  have hil:i< (l'.take pos ++ (n-1) :: l'.drop pos).length:=by rw [hlen_ins]; omega
  rw [hl_eq_ins,Qa hil]
  rcases Nat.lt_trichotomy i pos with hip | rfl | hip
  · rw [if_pos hip,List.getElem_append_left (by omega),List.getElem_take,
     Qa (by omega)]
  · rw [if_neg (lt_irrefl _),if_pos rfl,List.getElem_append_right (by omega)]
    simp [htake']
  · rw [if_neg (by omega),if_neg (by omega),List.getElem_append_right (by omega),
     Qa (by omega)]
    have hc:((n-1) :: l'.drop pos)[i-(l'.take pos).length]'(by simp [List.length_drop,hlen_l']; omega) =
     ((n-1) :: l'.drop pos)[(i-1-pos)+1]'(by simp [List.length_drop,hlen_l']; omega):=by
     congr 1; omega
    rw [hc,List.getElem_cons_succ,List.getElem_drop]
    congr 1; omega
 have hl'j:q.1[j]! = l'[j-1]!:=by
  have hjl:j< (l'.take pos ++ (n-1) :: l'.drop pos).length:=by rw [hlen_ins]; omega
  rw [hl_eq_ins,Qa hjl,Qa (by omega),List.getElem_append_right (by omega)]
  have hc:((n-1) :: l'.drop pos)[j-(l'.take pos).length]'(by simp [List.length_drop,hlen_l']; omega) =
   ((n-1) :: l'.drop pos)[(j-1-pos)+1]'(by simp [List.length_drop,hlen_l']; omega):=by
   congr 1; omega
  rw [hc,List.getElem_cons_succ,List.getElem_drop]
  congr 1; omega
 have hj_lt:l'[j-1]!< n-1-m.1:=hP_vals.2 (j-1) (by omega) (by omega)
 have hi_ge:n-1-m.1≤ q.1[i]!:=by
  rw [hl'i]
  split_ifs with h1 h2
  · exact hP_vals.1 i (by omega)
  · omega
  · exact hP_vals.1 (i-1) (by omega)
 omega
private lemma Qfj {n:ℕ} (hn:2≤ n) (q:Qf n) :
 let dec:=Qi (n-1) (by omega) (Qq hn q)
 let m:=dec.1
 let r:=n-1-m.1
 let k:=Qw (by omega) q-m.1
 Qu r k dec.2.1.1 dec.2.2.1=q.1:=by
 set pos:=Qw (by omega) q
 set dec:=Qi (n-1) (by omega) (Qq hn q)
 have hspec:=Qcu hn q
 dsimp only at hspec
 have hqlen:q.1.length=n:=(Qc q.1).mp q.2.1|>.1
 have hm_lt:dec.1.1< pos:=Qgd hn q
 have hm_isLt:dec.1.1< n-1:=dec.1.isLt
 have hPr:=(Qc dec.2.1.1).mp dec.2.1.2.1
 have hPL:(dec.2.1.1.map (·+(n-1-dec.1.1))).length=dec.1.1:=by simp [hPr.1]
 have hl'_dec:dec.2.1.1.map (·+(n-1-dec.1.1)) ++ dec.2.2.1=(Qq hn q).1 :=
  Qd1 (by omega) (Qq hn q)
 have hl_eq_ins:q.1=(Qq hn q).1.take pos ++ (n-1) :: (Qq hn q).1.drop pos :=
  Qfk hn q
 dsimp only
 rw [hl_eq_ins,← hl'_dec]
 unfold Qu
 rw [List.take_append,List.drop_append]
 simp only [hPL]
 conv_rhs =>
  rw [List.take_of_length_le (by simp [hPL]; omega),
   List.drop_of_length_le (by simp [hPL]; omega),List.nil_append]
 have hm_len:dec.2.1.1.length+(n-1-dec.1.1)=n-1:=by rw [hPr.1]; omega
 rw [hm_len]
 simp [List.append_assoc]
private lemma Qec {n:ℕ} (hn:2≤ n) (q:Qf n) :
 let dec:=Qi (n-1) (by omega) (Qq hn q)
 let Q:=dec.2.2
 let k:=Qw (by omega) q-dec.1.1
 ∃ j,j< (Qn Q.1).length∧(Qn Q.1)[j]! = k:=by
 set dec:=Qi (n-1) (by omega) (Qq hn q)
 set r:=n-1-dec.1.1
 set k:=Qw (by omega) q-dec.1.1
 have hspec:=Qcu hn q
 dsimp only at hspec
 have hqlen:q.1.length=n:=(Qc q.1).mp q.2.1|>.1
 have hm_lt:dec.1.1< Qw (by omega) q:=Qgd hn q
 have hm_isLt:dec.1.1< n-1:=dec.1.isLt
 have hk_ge1:1≤ k:=by omega
 have hk_le:k≤ r:=by omega
 have hQ_len:dec.2.2.1.length=r:=(Qc dec.2.2.1).mp dec.2.2.2.1|>.1
 have hk_mem:k∈Qn dec.2.2.1:=by
  rw [Qck hQ_len]
  refine ⟨hk_ge1,hk_le,?_⟩
  have hav_c:Qj (Qu r k dec.2.1.1 dec.2.2.1):=by
   have hcomb:Qu r k dec.2.1.1 dec.2.2.1=q.1:=Qfj hn q
   rw [hcomb]; exact q.2.2.1
  exact ((Qcv dec.2.1.2.1 dec.2.2.2.1 hk_le).mp hav_c).2
 rcases List.mem_iff_getElem.mp hk_mem with ⟨j,hj,hval⟩
 exact ⟨j,hj,by rw [Qa hj]; exact hval⟩
private noncomputable def Qcx {n:ℕ} (hn:2≤ n) (q:Qf n) :
 Fin (slots (Qi (n-1) (by omega) (Qq hn q)).2.2.1) :=
 ⟨Nat.find (Qec hn q),(Nat.find_spec (Qec hn q)).1⟩
private lemma Qg4 {n:ℕ} (hn:2≤ n) (q:Qf n) :
 let dec:=Qi (n-1) (by omega) (Qq hn q)
 (Qn dec.2.2.1)[(Qcx hn q).1]'(Qcx hn q).isLt =
   Qw (by omega) q-dec.1.1:=by
 calc (Qn _)[(Qcx hn q).1]'(Qcx hn q).isLt
  = (Qn _)[(Qcx hn q).1]!:=(Qa _).symm
  _=Qw (by omega) q - _:=(Nat.find_spec (Qec hn q)).2
private noncomputable def Qch (n:ℕ) (hn:2≤ n) :
 Qf n ≃
  Σ m:Fin (n-1),Qp m.1 × Σ q:Qf (n-1-m.1),Fin (slots q.1) where
 toFun:=fun q =>
  let dec:=Qi (n-1) (by omega) (Qq hn q)
  ⟨dec.1,dec.2.1,dec.2.2,Qcx hn q⟩
 invFun:=fun x =>
  let m:=x.1
  let P:=x.2.1
  let Q:=x.2.2.1
  let j:=x.2.2.2
  let r:=n-1-m.1
  let k:=(Qn Q.1)[j.1]'j.isLt
  have hk_mem:k∈Qn Q.1:=List.getElem_mem j.isLt
  have hQr:=(Qc Q.1).mp Q.2.1
  have hk_spec:1≤ k∧k≤ r∧Qj (Q.1.take k ++ r :: Q.1.drop k):=by
   have:=(Qck hQr.1).mp hk_mem
   omega
  have hperm_c:(Qu r k P.1 Q.1).Perm (List.range n):=by
   have hc:=Qd3 (k:=k) P.2.1 Q.2.1
   rwa [show m.1+r+1=n by omega] at hc
  ⟨Qu r k P.1 Q.1,hperm_c,
   (Qcv P.2.1 Q.2.1 hk_spec.2.1).mpr ⟨P.2.2,hk_spec.2.2⟩,
   Qeu P.2.1 Q.2.1 hk_spec.1 hk_spec.2.1 Q.2.2.2⟩
 left_inv:=fun q=>by
  apply Subtype.ext
  dsimp only
  have hval:=Qg4 hn q
  dsimp only at hval
  rw [hval]
  exact Qfj hn q
 right_inv := fun ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hindQ⟩,j⟩=>by
  set r:=n-1-m.1
  set k:=(Qn Q)[j.1]'j.isLt
  have hk_mem:k∈Qn Q:=List.getElem_mem j.isLt
  have hPr:=(Qc P).mp hP
  have hQr:=(Qc Q).mp hQ
  have hk_spec:1≤ k∧k≤ r∧Qj (Q.take k ++ r :: Q.drop k):=by
   have:=(Qck hQr.1).mp hk_mem
   omega
  have hperm_c:(Qu r k P Q).Perm (List.range n):=by
   have hc:=Qd3 (k:=k) hP hQ
   rwa [show m.1+r+1=n by omega] at hc
  let L_obj:Qf n :=
   ⟨Qu r k P Q,hperm_c,
    (Qcv hP hQ hk_spec.2.1).mpr ⟨hAP,hk_spec.2.2⟩,
    Qeu hP hQ hk_spec.1 hk_spec.2.1 hindQ⟩
  have hL_pr:=(Qc L_obj.1).mp L_obj.2.1
  have hL_mk:L_obj.1[m.1+k]! = n-1:=by
   have hr:=Qs hPr.1 hQ hk_spec.2.1 (u:=k) (by omega)
   have hqk:(Q.take k ++ r :: Q.drop k)[k]! = r:=by
    rw [Qa (by simp [List.length_take,List.length_drop,hQr.1]; omega),
     List.getElem_append_right (by simp [hQr.1])]
    simp [hQr.1,hk_spec.2.1]
   rw [hqk,if_pos rfl] at hr
   change (Qu r k P Q)[m.1+k]! = n-1
   rw [hr]; omega
  have hpos_eq:Qw (by omega) L_obj=m.1+k:=by
   have hspec:=Qcu hn L_obj
   dsimp only at hspec
   rw [Qa hspec.1] at hspec
   rw [Qa (by rw [hL_pr.1]; omega)] at hL_mk
   exact hL_pr.2.1.getElem_inj_iff.mp (hspec.2.1.trans hL_mk.symm)
  have hPL:(P.map (·+r)).length=m.1:=by simp [hPr.1]
  have hQ_take:(Q.take k).length=k:=by simp [hQr.1,hk_spec.2.1]
  have herase_eq:Qq hn L_obj =
   ⟨P.map (·+r) ++ Q,
    by simpa [show m.1+r=n-1 by omega] using Qcb hP hQ,
    (Qcc hP hQ).mpr ⟨hAP,hAQ⟩⟩:=by
   apply Subtype.ext
   dsimp only [Qq,L_obj]
   rw [hpos_eq]
   unfold Qu
   rw [List.take_append,List.drop_append]
   simp only [hPL,hPr.1]
   rw [List.take_of_length_le (l:=P.map (·+r)) (by omega),
    List.drop_of_length_le (l:=P.map (·+r)) (by omega),List.nil_append]
   rw [show m.1+k-m.1=k by omega,show m.1+k+1-m.1=k+1 by omega]
   rw [List.take_append_of_le_length (by omega),List.take_take,min_self]
   have hdrop_q:(Q.take k ++ (m.1+r) :: Q.drop k).drop (k+1)=Q.drop k:=by
    have hlen1:(Q.take k ++ [m.1+r]).length=k+1:=by simp [hQ_take]
    have heq_app:Q.take k ++ (m.1+r) :: Q.drop k=(Q.take k ++ [m.1+r]) ++ Q.drop k:=by
     simp
    rw [heq_app,List.drop_append,List.drop_of_length_le (by omega),List.nil_append,
     show k+1-(Q.take k ++ [m.1+r]).length=0 by omega,List.drop_zero]
   rw [hdrop_q,List.append_assoc,List.take_append_drop]
  have hdec_eq:Qi (n-1) (by omega) (Qq hn L_obj) =
   ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hindQ⟩⟩:=by
   have heq_sub :
    (⟨P.map (·+r) ++ Q,
      by simpa [show m.1+r=n-1 by omega] using Qcb hP hQ,
      (Qcc hP hQ).mpr ⟨hAP,hAQ⟩⟩:Qp (n-1)) =
    (Qi (n-1) (by omega)).symm
      ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hindQ⟩⟩ :=
    Subtype.ext rfl
   rw [herase_eq,heq_sub]
   exact (Qi (n-1) (by omega)).apply_symm_apply _
  dsimp only
  change (⟨(Qi (n-1) (by omega) (Qq hn L_obj)).1,
   (Qi (n-1) (by omega) (Qq hn L_obj)).2.1,
   ⟨(Qi (n-1) (by omega) (Qq hn L_obj)).2.2,
     Qcx hn L_obj⟩⟩ :
   Σ m:Fin (n-1),Qp m.1 × Σ q:Qf (n-1-m.1),Fin (slots q.1)) =
   ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hindQ⟩,j⟩
  have hlift:∀ (x:Σ m:Fin (n-1),Qp m.1 × Qf (n-1-m.1))
   (m0:Fin (n-1)) (P0:Qp m0.1) (Q0:Qf (n-1-m0.1)) (j0:Fin (slots Q0.1))
   (hxy:x=⟨m0,P0,Q0⟩) (j':Fin (slots x.2.2.1))
   (hj':(Qn x.2.2.1)[j'.1]'j'.isLt=(Qn Q0.1)[j0.1]'j0.isLt),
   (⟨x.1, x.2.1,⟨x.2.2,j'⟩⟩ :
     Σ m:Fin (n-1),Qp m.1 × Σ q:Qf (n-1-m.1),Fin (slots q.1)) =
   ⟨m0,P0,⟨Q0,j0⟩⟩:=by
   rintro x m0 P0 Q0 j0 rfl j' hj'
   congr 1
   dsimp only
   congr 1
   refine Sigma.ext rfl ?_
   rw [heq_iff_eq]
   apply Fin.ext
   have hpw:=List.pairwise_iff_getElem.mp (Qex Q0.1)
   by_contra hne
   rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
   · exact (Nat.ne_of_lt (hpw j'.1 j0.1 j'.isLt j0.isLt hlt)) hj'
   · exact (Nat.ne_of_lt (hpw j0.1 j'.1 j0.isLt j'.isLt hgt)) hj'.symm
  refine hlift _ m ⟨P,hP,hAP⟩ ⟨Q,hQ,hAQ,hindQ⟩ j hdec_eq (Qcx hn L_obj) ?_
  have hval:=Qg4 hn L_obj
  dsimp only at hval
  rw [hval,hpos_eq]
  have hm_eq:(Qi (n-1) (by omega) (Qq hn L_obj)).1=m :=
   congrArg Sigma.fst hdec_eq
  rw [hm_eq]
  change (m.1+k)-m.1=k
  omega
def Qe:ℕ→ (ℕ→ ℕ) × (ℕ→ ℕ)
 | 0=>(fun _=>0,fun s=>if s=0 then 1 else 0)
 | 1=>(fun s=>if s=1 then 1 else 0,fun s=>if s=1 then 1 else 0)
 | n + 2 =>
   let I := fun s =>
    if s< 2 then 0
    else∑m∈Finset.range (n+1),if _hm:m< n+2 then
     ∑ t∈Finset.range (s-1),
       (Qe m).2 t*∑ u∈Finset.Ico (s-t-1) (n+2-m),(Qe (n+1-m)).1 u
    else 0
   let A := fun s =>
    I s +∑m∈Finset.Ico 1 (n+2),if _hm:1≤ m∧m< n+2 then
      ∑ t∈Finset.range (s+1),
        (Qe m).2 t*(Qe (n+2-m)).1 (s-t)
    else 0
   (I,A)
private lemma Qb2 (n s:ℕ) :
 (Qe (n+2)).1 s =
   if s< 2 then 0
   else∑m∈Finset.range (n+1),∑ t∈Finset.range (s-1),
    (Qe m).2 t*∑ u∈Finset.Ico (s-t-1) (n+2-m),(Qe (n+1-m)).1 u:=by
 simp only [Qe]
 split_ifs with hs
 · rfl
 · refine Finset.sum_congr rfl fun m hm=>?_
   exact dif_pos (by rw [Finset.mem_range] at hm; omega)
private lemma Qfv (n s:ℕ) :
 (Qe (n+2)).2 s =
   (Qe (n+2)).1 s+∑ m∈Finset.Ico 1 (n+2),∑ t∈Finset.range (s+1),
     (Qe m).2 t*(Qe (n+2-m)).1 (s-t):=by
 simp only [Qe]
 congr 1
 refine Finset.sum_congr rfl fun m hm=>?_
 rw [Finset.mem_Ico] at hm
 exact dif_pos hm
private lemma Qcj {k:ℕ} {β:Fin k→ Type*} [∀ i,Finite (β i)] :
 Nat.card (Σ i:Fin k,β i) =∑i:Fin k,Nat.card (β i):=by
 let:∀ i,Fintype (β i):=fun i=>Fintype.ofFinite (β i)
 rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
 refine Finset.sum_congr rfl fun i _=>(Nat.card_eq_fintype_card).symm
private lemma Qj3 (n s:ℕ) :
 Nat.card {q:Qf n // slots q.1=s}=(Qe n).1 s ∧
 Nat.card {p:Qp n // slots p.1=s}=(Qe n).2 s:=by
 induction n using Nat.strong_induction_on generalizing s with
 | h n ih =>
   rcases n with _ | _ | n
   · constructor
     · have h_empty:IsEmpty {q:Qf 0 // slots q.1=s}:=⟨fun q=>by
        have h1:=q.1.2.2.2.1
        have h0:=(Qc q.1.1).mp q.1.2.1|>.1
        omega⟩
       let:Fintype {q:Qf 0 // slots q.1=s}:=Fintype.ofFinite _
       rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]; simp [Qe]
     · simp only [Qe]
       by_cases hs:s=0
       · subst hs
         have h_uniq:Unique {p:Qp 0 // slots p.1=0} :=
          { default:=⟨⟨[],List.Perm.refl _,fun _ _ _ _ _ _ _ ht _=>by simp at ht⟩,
             by simp [slots,Qn]⟩
            uniq:=fun ⟨⟨l,hl,_⟩,_⟩=>by
             apply Subtype.ext; apply Subtype.ext
             exact List.eq_nil_of_length_eq_zero ((Qc l).mp hl).1 }
         simp
       · have h_empty:IsEmpty {p:Qp 0 // slots p.1=s}:=⟨fun p=>by
          have h0:p.1.1=[]:=List.eq_nil_of_length_eq_zero ((Qc p.1.1).mp p.1.2.1).1
          have hs0:slots p.1.1=0:=by simp [h0,slots,Qn]
          exact hs (p.2.symm.trans hs0)⟩
         let:Fintype {p:Qp 0 // slots p.1=s}:=Fintype.ofFinite _
         rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero,if_neg hs]
   · have h_av1:∀ p:Qp 1,p.1=[0]∧slots p.1=1:=fun ⟨l,hperm,hav⟩=>by
      have hlen:=(Qc l).mp hperm|>.1
      rcases l with _ | ⟨a,_ | ⟨b,t⟩⟩<;> simp at hlen
      have ha:a=0:=by have:=(Qc [a]).mp hperm|>.2.2 a (by simp); omega
      subst ha
      refine ⟨rfl,?_⟩
      have hav01:Qj [0,1]:=fun i j k t hij hjk hkt ht ⟨h1,h2,h3⟩=>by
       simp at ht; omega
      simp [slots,Qn,hav01]
     have h_ind1:Qc8 [0]:=⟨by simp,fun c hc1 hc2=>by simp at hc2; omega⟩
     have hdp1_1:(Qe 1).1 s=if s=1 then 1 else 0:=by unfold Qe; rfl
     have hdp1_2:(Qe 1).2 s=if s=1 then 1 else 0:=by unfold Qe; rfl
     constructor
     · rw [hdp1_1]
       by_cases hs:s=1
       · subst hs
         have h_uniq:Unique {q:Qf 1 // slots q.1=1} :=
          { default:=⟨⟨[0],List.Perm.refl _,fun _ _ _ _ hij hjk hkt ht _=>by simp at ht; omega,h_ind1⟩,
             (h_av1 ⟨[0],List.Perm.refl _,fun _ _ _ _ hij hjk hkt ht _=>by simp at ht; omega⟩).2⟩
            uniq:=fun ⟨⟨l,hp,ha,hi⟩,_⟩=>by
             apply Subtype.ext; apply Subtype.ext
             exact (h_av1 ⟨l,hp,ha⟩).1 }
         let:Unique {q:Qf 1 // slots q.1=1}:=h_uniq
         exact Nat.card_unique
       · have h_empty:IsEmpty {q:Qf 1 // slots q.1=s}:=⟨fun q =>
          hs (q.2.symm.trans (h_av1 ⟨q.1.1,q.1.2.1,q.1.2.2.1⟩).2)⟩
         let:Fintype {q:Qf 1 // slots q.1=s}:=Fintype.ofFinite _
         rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero,if_neg hs]
     · rw [hdp1_2]
       by_cases hs:s=1
       · subst hs
         have h_uniq:Unique {p:Qp 1 // slots p.1=1} :=
          { default:=⟨⟨[0],List.Perm.refl _,fun _ _ _ _ hij hjk hkt ht _=>by simp at ht; omega⟩,
             (h_av1 ⟨[0],List.Perm.refl _,fun _ _ _ _ hij hjk hkt ht _=>by simp at ht; omega⟩).2⟩
            uniq:=fun ⟨p,_⟩=>by
             apply Subtype.ext; apply Subtype.ext
             exact (h_av1 p).1 }
         let:Unique {p:Qp 1 // slots p.1=1}:=h_uniq
         exact Nat.card_unique
       · have h_empty:IsEmpty {p:Qp 1 // slots p.1=s}:=⟨fun p =>
          hs (p.2.symm.trans (h_av1 p.1).2)⟩
         let:Fintype {p:Qp 1 // slots p.1=s}:=Fintype.ofFinite _
         rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero,if_neg hs]
   · have h_ind_card:Nat.card {q:Qf (n+2) // slots q.1=s}=(Qe (n+2)).1 s:=by
      rw [Qb2]
      have heq_slots:∀ (x:Σ m:Fin (n+1),Qp m.1 × Σ q:Qf (n+1-m.1),Fin (slots q.1)),
       slots ((Qch (n+2) (by omega)).symm x).1 =
        slots x.2.1.1+x.2.2.2.1+2:=by
       rintro ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hindQ⟩,j⟩
       set r:=n+1-m.1
       set k:=(Qn Q)[j.1]'j.isLt
       have h_comb_eq:((Qch (n+2) (by omega)).symm
        ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,hindQ⟩,j⟩).1=Qu r k P Q:=rfl
       rw [h_comb_eq]
       have hk_mem:k∈Qn Q:=List.getElem_mem j.isLt
       have hQr:=(Qc Q).mp hQ
       have hk_spec:1≤ k∧k≤ r∧Qj (Q.take k ++ r :: Q.drop k):=by
        have:=(Qck hQr.1).mp hk_mem; omega
       rw [Qjq hP hQ hAP hk_spec.2.2 hk_spec.2.1]
       have h1r:1≤ r:=by rw [←hQr.1]; exact hindQ.1
       rw [Qhd hQ h1r hAQ hindQ j.isLt]
       dsimp only
       omega
      have e0 : {q:Qf (n+2) // slots q.1=s} ≃
       {x:Σ m:Fin (n+1),Qp m.1 × Σ q:Qf (n+1-m.1),Fin (slots q.1) //
         slots x.2.1.1+x.2.2.2.1+2=s} :=
       Equiv.subtypeEquiv (Qch (n+2) (by omega)) fun q=>by
        have hinv:(Qch (n+2) (by omega)).symm
         ((Qch (n+2) (by omega)) q)=q :=
         (Qch (n+2) (by omega)).left_inv q
        rw [←heq_slots ((Qch (n+2) (by omega)) q),hinv]
      have e1:{q:Qf (n+2) // slots q.1=s} ≃
       Σ m:Fin (n+1),{y:Qp m.1 × Σ q:Qf (n+1-m.1),Fin (slots q.1) //
         slots y.1.1+y.2.2.1+2=s} :=
       Equiv.trans e0
        { toFun:=fun ⟨⟨m,y⟩,hy⟩=>⟨m,⟨y,hy⟩⟩
          invFun:=fun ⟨m,⟨y,hy⟩⟩=>⟨⟨m,y⟩,hy⟩
          left_inv:=fun ⟨⟨m,y⟩,hy⟩=>rfl
          right_inv:=fun ⟨m,⟨y,hy⟩⟩=>rfl }
      by_cases hs2:s< 2
      · rw [if_pos hs2]
        have h_empty:IsEmpty {q:Qf (n+2) // slots q.1=s}:=⟨fun q=>by
         rcases e1 q with ⟨m,⟨y,hy⟩⟩
         omega⟩
        let:Fintype {q:Qf (n+2) // slots q.1=s}:=Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card,Fintype.card_eq_zero]
      · rw [if_neg hs2]
        have hpair_prod:∀ (m:Fin (n+1)) (t' t:Fin (s-1)) (ht:t'=t)
         (u':Finset.Ico (s-t'.1-1) (n+2-m.1))
         (u:Finset.Ico (s-t.1-1) (n+2-m.1)) (hu:u'.1=u.1)
         (p':{p:Qp m.1 // slots p.1=t'.1}) (p:{p:Qp m.1 // slots p.1=t.1}) (hp:p'.1=p.1)
         (q':{q:Qf (n+1-m.1) // slots q.1=u'.1}) (q:{q:Qf (n+1-m.1) // slots q.1=u.1}) (hq:q'.1=q.1),
         HEq (⟨u',p',q'⟩:Σ u:Finset.Ico (s-t'.1-1) (n+2-m.1),
          {p:Qp m.1 // slots p.1=t'.1} × {q:Qf (n+1-m.1) // slots q.1=u.1})
          (⟨u,p,q⟩:Σ u:Finset.Ico (s-t.1-1) (n+2-m.1),
          {p:Qp m.1 // slots p.1=t.1} × {q:Qf (n+1-m.1) // slots q.1=u.1}):=by
         rintro m t' t rfl u' u hu p' p hp q' q hq
         rw [heq_iff_eq]
         have hu_eq:u'=u:=Subtype.ext hu
         subst hu_eq
         exact Sigma.ext rfl (by rw [heq_iff_eq]; exact Prod.ext (Subtype.ext hp) (Subtype.ext hq))
        have e2 (m:Fin (n+1)) :
         {y:Qp m.1 × Σ q:Qf (n+1-m.1),Fin (slots q.1) //
           slots y.1.1+y.2.2.1+2=s} ≃
         Σ t:Fin (s-1),Σ u:Finset.Ico (s-t.1-1) (n+2-m.1),
           {p:Qp m.1 // slots p.1=t.1} ×
           {q:Qf (n+1-m.1) // slots q.1=u.1} :=
         { toFun:=fun ⟨⟨p,⟨q,j⟩⟩,hpj⟩ =>
            have hpj':slots p.1+j.1+2=s:=hpj
            have hqlen:q.1.length=n+1-m.1:=(Qc q.1).mp q.2.1|>.1
            have hq_le:slots q.1≤ n+1-m.1:=(Qee q.1).trans hqlen.le
            have hm_lt:=m.isLt
            have hj_lt:=j.isLt
            ⟨⟨slots p.1,by omega⟩,
             ⟨slots q.1,Finset.mem_Ico.mpr (by change s-slots p.1-1≤ slots q.1∧slots q.1< n+2-m.1; omega)⟩,
             ⟨p,rfl⟩,⟨q,rfl⟩⟩
           invFun:=fun ⟨t,u,⟨p,hp⟩,⟨q,hq⟩⟩ =>
            have hu:=Finset.mem_Ico.mp u.2
            ⟨⟨p,⟨q,⟨s-t.1-2,by rw [hq]; omega⟩⟩⟩,by dsimp only; rw [hp]; omega⟩
           left_inv:=fun ⟨⟨p,⟨q,j⟩⟩,hpj⟩=>by
            apply Subtype.ext
            dsimp only
            congr 1
            refine Sigma.ext rfl ?_
            rw [heq_iff_eq]
            apply Fin.ext
            dsimp only at hpj ⊢
            omega
           right_inv:=fun ⟨t,u,⟨p,hp⟩,⟨q,hq⟩⟩=>by
            refine Sigma.ext (Fin.ext hp) ?_
            exact hpair_prod m ⟨slots p.1,_⟩ t (Fin.ext hp) ⟨slots q.1,_⟩ u hq
             ⟨p,rfl⟩ ⟨p,hp⟩ rfl ⟨q,rfl⟩ ⟨q,hq⟩ rfl }
        rw [Nat.card_congr e1,Qcj]
        rw [Fin.sum_univ_eq_sum_range (fun m=>Nat.card
         {y:Qp m × Σ q:Qf (n+1-m),Fin (slots q.1) //
           slots y.1.1+y.2.2.1+2=s}) (n+1)]
        refine Finset.sum_congr rfl fun m hm=>?_
        rw [Finset.mem_range] at hm
        let mfin:Fin (n+1):=⟨m,hm⟩
        rw [Nat.card_congr (e2 mfin),Qcj]
        rw [Fin.sum_univ_eq_sum_range (fun t=>Nat.card
         (Σ u:Finset.Ico (s-t-1) (n+2-m),
           {p:Qp m // slots p.1=t} × {q:Qf (n+1-m) // slots q.1=u.1})) (s-1)]
        refine Finset.sum_congr rfl fun t ht=>?_
        let : ∀ u:Finset.Ico (s-t-1) (n+2-m),Fintype
            ({p:Qp m // slots p.1=t} × {q:Qf (n+1-m) // slots q.1=u.1}) :=
         fun u=>Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
        have hsum:(∑ u:Finset.Ico (s-t-1) (n+2-m),
         Fintype.card ({p:Qp m // slots p.1=t} × {q:Qf (n+1-m) // slots q.1=u.1})) =
         ∑ u∈Finset.Ico (s-t-1) (n+2-m),
           Nat.card {p:Qp m // slots p.1=t}*Nat.card {q:Qf (n+1-m) // slots q.1=u}:=by
         rw [←Finset.sum_coe_sort (Finset.Ico (s-t-1) (n+2-m)) (fun u =>
          Nat.card {p:Qp m // slots p.1=t}*Nat.card {q:Qf (n+1-m) // slots q.1=u})]
         refine Finset.sum_congr rfl fun u _=>?_
         rw [←Nat.card_eq_fintype_card,Nat.card_prod]
        rw [hsum,← Finset.mul_sum]
        rw [(ih m (by omega) t).2]
        congr 1
        refine Finset.sum_congr rfl fun u _=>?_
        exact (ih (n+1-m) (by omega) u).1
     refine ⟨h_ind_card,?_⟩
     rw [Qfv]
     have heq_skew:∀ (x:Σ m:Fin (n+2),Qp m.1 × Qf (n+2-m.1)),
      slots ((Qi (n+2) (by omega)).symm x).1 =
       slots x.2.1.1+slots x.2.2.1:=by
      rintro ⟨m,⟨P,hP,hAP⟩,⟨Q,hQ,hAQ,_⟩⟩
      exact Qll hP hQ hAP hAQ
     have e0 : {p:Qp (n+2) // slots p.1=s} ≃
      {x:Σ m:Fin (n+2),Qp m.1 × Qf (n+2-m.1) //
        slots x.2.1.1+slots x.2.2.1=s} :=
      Equiv.subtypeEquiv (Qi (n+2) (by omega)) fun p=>by
       have hinv:(Qi (n+2) (by omega)).symm
        ((Qi (n+2) (by omega)) p)=p :=
        (Qi (n+2) (by omega)).left_inv p
       rw [←heq_skew ((Qi (n+2) (by omega)) p),hinv]
     have e1:{p:Qp (n+2) // slots p.1=s} ≃
      Σ m:Fin (n+2),{y:Qp m.1 × Qf (n+2-m.1) //
        slots y.1.1+slots y.2.1=s} :=
      Equiv.trans e0
       { toFun:=fun ⟨⟨m,y⟩,hy⟩=>⟨m,⟨y,hy⟩⟩
         invFun:=fun ⟨m,⟨y,hy⟩⟩=>⟨⟨m,y⟩,hy⟩
         left_inv:=fun ⟨⟨m,y⟩,hy⟩=>rfl
         right_inv:=fun ⟨m,⟨y,hy⟩⟩=>rfl }
     have e2 (m:ℕ) :
      {y:Qp m × Qf (n+2-m) // slots y.1.1+slots y.2.1=s} ≃
      Σ t:Fin (s+1),{p:Qp m // slots p.1=t.1} ×
        {q:Qf (n+2-m) // slots q.1=s-t.1} :=
      { toFun := fun ⟨⟨p,q⟩,hpq⟩ =>
         have hpq':slots p.1+slots q.1=s:=hpq
         ⟨⟨slots p.1,by omega⟩,⟨p,rfl⟩,⟨q,by change slots q.1=s-slots p.1; omega⟩⟩
        invFun:=fun ⟨t,⟨p,hp⟩,⟨q,hq⟩⟩=>⟨⟨p,q⟩,by dsimp only; rw [hp,hq]; omega⟩
        left_inv:=fun ⟨⟨p,q⟩,hpq⟩=>by apply Subtype.ext; rfl
        right_inv:=fun ⟨t,⟨p,hp⟩,⟨q,hq⟩⟩=>by
         refine Sigma.ext (Fin.ext hp) ?_
         have hpr:∀ (t' t:Fin (s+1)) (ht:t'=t)
          (p':{p:Qp m // slots p.1=t'.1}) (p:{p:Qp m // slots p.1=t.1}) (hp':p'.1=p.1)
          (q':{q:Qf (n+2-m) // slots q.1=s-t'.1})
          (q:{q:Qf (n+2-m) // slots q.1=s-t.1}) (hq':q'.1=q.1),
          HEq (p',q') (p,q):=by
          rintro t' t rfl p' p hp' q' q hq'
          rw [heq_iff_eq]
          exact Prod.ext (Subtype.ext hp') (Subtype.ext hq')
         exact hpr ⟨slots p.1,_⟩ t (Fin.ext hp) ⟨p,rfl⟩ ⟨p,hp⟩ rfl ⟨q,_⟩ ⟨q,hq⟩ rfl }
     rw [Nat.card_congr e1,Qcj]
     rw [Fin.sum_univ_eq_sum_range (fun m=>Nat.card
      {y:Qp m × Qf (n+2-m) // slots y.1.1+slots y.2.1=s}) (n+2)]
     rw [←Nat.Ico_zero_eq_range,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+2)]
     congr 1
     · rw [Nat.card_congr (e2 0),Qcj]
       rw [Fin.sum_univ_eq_sum_range (fun t=>Nat.card
        ({p:Qp 0 // slots p.1=t} × {q:Qf (n+2-0) // slots q.1=s-t})) (s+1)]
       have h0_sum:(∑ t∈Finset.range (s+1),Nat.card
        ({p:Qp 0 // slots p.1=t} × {q:Qf (n+2-0) // slots q.1=s-t})) =
        Nat.card {q:Qf (n+2) // slots q.1=s}:=by
        trans∑t∈Finset.range (s+1),
         (if t=0 then Nat.card {q:Qf (n+2) // slots q.1=s} else 0)
        · refine Finset.sum_congr rfl fun t _=>?_
          rw [Nat.card_prod,(ih 0 (by omega) t).2]
          simp only [Qe]
          split_ifs with ht0
          · subst ht0; simp
          · simp
        · simp
       rw [h0_sum,h_ind_card]
     · refine Finset.sum_congr rfl fun m hm=>?_
       rw [Finset.mem_Ico] at hm
       rw [Nat.card_congr (e2 m),Qcj]
       rw [Fin.sum_univ_eq_sum_range (fun t=>Nat.card
        ({p:Qp m // slots p.1=t} × {q:Qf (n+2-m) // slots q.1=s-t})) (s+1)]
       refine Finset.sum_congr rfl fun t _=>?_
       rw [Nat.card_prod,(ih m (by omega) t).2,(ih (n+2-m) (by omega) (s-t)).1]
end DPAndCount
section AlgebraicPart
private lemma Qf3 {n s:ℕ} (hs:n< s) :
 (Qe n).1 s=0∧(Qe n).2 s=0:=by
 have h1:=Qj3 n s
 have h_empty1:IsEmpty {q:Qf n // slots q.1=s}:=⟨fun q=>by
  have hlen:q.1.1.length=n:=(Qc q.1.1).mp q.1.2.1|>.1
  have hle:slots q.1.1≤ n:=(Qee q.1.1).trans hlen.le
  omega⟩
 have h_empty2:IsEmpty {p:Qp n // slots p.1=s}:=⟨fun p=>by
  have hlen:p.1.1.length=n:=(Qc p.1.1).mp p.1.2.1|>.1
  have hle:slots p.1.1≤ n:=(Qee p.1.1).trans hlen.le
  omega⟩
 let:Fintype {q:Qf n // slots q.1=s}:=Fintype.ofFinite _
 let:Fintype {p:Qp n // slots p.1=s}:=Fintype.ofFinite _
 constructor
 · rw [←h1.1,Nat.card_eq_fintype_card,Fintype.card_eq_zero]
 · rw [←h1.2,Nat.card_eq_fintype_card,Fintype.card_eq_zero]
private lemma Qh0 (n:ℕ) :
 Nat.card (Qp n) =∑s∈Finset.range (n+1),(Qe n).2 s:=by
 have e : Qp n ≃ Σ s:Fin (n+1),{p:Qp n // slots p.1=s.1} :=
  { toFun := fun p =>
     have hlen:p.1.length=n:=(Qc p.1).mp p.2.1|>.1
     have hle:slots p.1≤ n:=(Qee p.1).trans hlen.le
     ⟨⟨slots p.1,by omega⟩,⟨p,rfl⟩⟩
    invFun:=fun ⟨_,p⟩=>p.1
    left_inv:=fun _=>rfl
    right_inv:=fun ⟨s,⟨p,hp⟩⟩=>by
     refine Sigma.ext (Fin.ext hp) ?_
     have hpr:∀ (s' s:Fin (n+1)) (hs:s'=s)
      (p':{p:Qp n // slots p.1=s'.1}) (p:{p:Qp n // slots p.1=s.1}),
      p'.1=p.1→ HEq p' p:=by
      rintro s' s rfl p' p hpp
      rw [heq_iff_eq]
      exact Subtype.ext hpp
     exact hpr ⟨slots p.1,_⟩ s (Fin.ext hp) ⟨p,rfl⟩ ⟨p,hp⟩ rfl }
 rw [Nat.card_congr e,Qcj]
 rw [Fin.sum_univ_eq_sum_range (fun s=>Nat.card {p:Qp n // slots p.1=s}) (n+1)]
 refine Finset.sum_congr rfl fun s _=>(Qj3 n s).2
private lemma Qbl {R:Type*} [CommRing R] (f:PowerSeries R) (n:ℕ) :
 PowerSeries.coeff (n+1) (PowerSeries.X*f)=PowerSeries.coeff n f:=by
 rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
  PowerSeries.coeff i PowerSeries.X*PowerSeries.coeff j f)]
 rw [Finset.sum_eq_single 1]
 · simp [PowerSeries.coeff_X]
 · intro i _ hi; simp [PowerSeries.coeff_X,hi]
 · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
private lemma Qpd {R:Type*} [CommRing R] (f:PowerSeries R) :
 PowerSeries.coeff 0 (PowerSeries.X*f)=0:=by
 rw [PowerSeries.coeff_zero_eq_constantCoeff,map_mul,PowerSeries.constantCoeff_X,zero_mul]
private lemma Qdt (f g:PowerSeries ℚ) :
 PowerSeries.derivative ℚ (f*g)=f*PowerSeries.derivative ℚ g+g*PowerSeries.derivative ℚ f :=
 (PowerSeries.derivative ℚ).leibniz f g
private lemma Qht {R:Type*} [CommRing R] (f:PowerSeries R) (n:ℕ) :
 PowerSeries.coeff (n+1) (f*PowerSeries.X)=PowerSeries.coeff n f:=by
 rw [mul_comm,Qbl]
private lemma Qc2 {R S:Type*} [CommRing R] [CommRing S]
 (φ:R →+* S) (f:PowerSeries R) :
 PowerSeries.constantCoeff (PowerSeries.map φ f)=φ (PowerSeries.constantCoeff f):=by
 rw [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
  PowerSeries.coeff_zero_eq_constantCoeff]
private lemma Qbk {R:Type*} [CommRing R] [IsDomain R]
 {h g:PowerSeries R} (hc:PowerSeries.constantCoeff h≠0) (h0:h*g=0):g=0:=by
 ext n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have hc0:PowerSeries.coeff n (h*g)=0:=by rw [h0,map_zero]
   rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i h*PowerSeries.coeff j g)] at hc0
   rw [Finset.sum_range_succ'] at hc0
   have hrest:(∑ i∈Finset.range n,
    PowerSeries.coeff (i+1) h*PowerSeries.coeff (n-(i+1)) g)=0 :=
    Finset.sum_eq_zero fun i hi=>by
     rw [Finset.mem_range] at hi
     rw [ih (n-(i+1)) (by omega),map_zero,mul_zero]
   rw [hrest,zero_add,Nat.sub_zero,PowerSeries.coeff_zero_eq_constantCoeff] at hc0
   rw [map_zero]
   exact (mul_eq_zero.mp hc0).resolve_left hc
private lemma Qef {R:Type*} [CommRing R] [IsDomain R]
 {c:R} (hc:c≠0) {g:PowerSeries R}
 (h0:PowerSeries.C c*PowerSeries.X*g=0):g=0:=by
 ext n
 have h1:PowerSeries.coeff (n+1) (PowerSeries.C c*PowerSeries.X*g)=0:=by
  rw [h0,map_zero]
 rw [mul_assoc,PowerSeries.coeff_C_mul,Qbl] at h1
 rw [map_zero]
 exact (mul_eq_zero.mp h1).resolve_left hc
private noncomputable def Qbf:PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ :=
 PowerSeries.map (Polynomial.evalRingHom 1)
private noncomputable def Qbw:PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) :=
 PowerSeries.map Polynomial.C
private lemma Qho (f:PowerSeries ℚ):Qbf (Qbw f)=f:=by
 ext n
 simp [Qbf,Qbw,PowerSeries.coeff_map]
private lemma Qol:Qbf (PowerSeries.X:PowerSeries (Polynomial ℚ))=PowerSeries.X:=by
 ext n
 simp [Qbf,PowerSeries.coeff_X]
private lemma Ql1 (p:Polynomial ℚ) :
 Qbf (PowerSeries.C p)=PowerSeries.C (Polynomial.eval 1 p):=by
 ext n
 simp [Qbf,PowerSeries.coeff_C]
private lemma Qlu:Qbw (PowerSeries.X:PowerSeries ℚ)=PowerSeries.X:=by
 ext n
 simp [Qbw,PowerSeries.coeff_X]
private def Qdq:ℕ→ ℚ
 | 0=>1
 | n+1=>∑ i∈Finset.range (n+1),if _hi:i< n+1 then Qdq i*Qdq (n-i) else 0
private lemma Qmv (n:ℕ) :
 Qdq (n+1) =∑i∈Finset.range (n+1),Qdq i*Qdq (n-i):=by
 simp only [Qdq]
 refine Finset.sum_congr rfl fun i hi=>dif_pos (Finset.mem_range.mp hi)
private noncomputable def Qig:PowerSeries ℚ:=PowerSeries.mk Qdq
private lemma Qom:Qig=1+PowerSeries.X*Qig^2:=by
 ext n
 rcases n with _ | n
 · simp [Qig,Qdq]
 · rw [Qig, PowerSeries.coeff_mk,Qmv,map_add,PowerSeries.coeff_one,
    if_neg (by omega),zero_add,Qbl,pow_two,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
     PowerSeries.coeff i (PowerSeries.mk Qdq)*PowerSeries.coeff j (PowerSeries.mk Qdq))]
   simp [PowerSeries.coeff_mk]
private noncomputable def C2:PowerSeries ℚ :=
 Qig.subst (2*PowerSeries.X)
private lemma Qq0:C2=1+2*PowerSeries.X*C2^2:=by
 have hhas:PowerSeries.HasSubst (2*PowerSeries.X:PowerSeries ℚ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
 have h:=congrArg (PowerSeries.substAlgHom hhas) Qom
 rw [map_add,map_one,map_mul,map_pow,PowerSeries.substAlgHom_X,
  PowerSeries.coe_substAlgHom] at h
 simpa [C2,mul_assoc] using h
private noncomputable def Qbo:PowerSeries ℚ:=1-4*PowerSeries.X*C2
private lemma Qgq:PowerSeries.constantCoeff Qbo=1:=by
 simp [Qbo]
private lemma Qjl:Qbo^2=1-8*PowerSeries.X:=by
 have hC : C2-2*PowerSeries.X*C2^2=1:=by
  calc C2 - 2*PowerSeries.X*C2^2=(1+2*PowerSeries.X*C2^2)-2*PowerSeries.X*C2^2:=by
        rw [←Qq0]
   _=1:=by ring
 calc Qbo^2=1-8*PowerSeries.X*(C2-2*PowerSeries.X*C2^2):=by
       simp only [Qbo]; ring
  _=1-8*PowerSeries.X:=by rw [hC,mul_one]
private noncomputable def Qcm:PowerSeries ℚ :=
 PowerSeries.mk fun n =>
  PowerSeries.coeff (n+1) (1+20*PowerSeries.X-8*PowerSeries.X^2-(1-8*PowerSeries.X)*Qbo)/ 32
private lemma Qmf :
 32*PowerSeries.X*Qcm =
  1+20*PowerSeries.X-8*PowerSeries.X^2-(1-8*PowerSeries.X)*Qbo:=by
 ext n
 rcases n with _ | n
 · simp [Qgq,PowerSeries.coeff_zero_eq_constantCoeff]
 · rw [mul_assoc,show (32:PowerSeries ℚ)=PowerSeries.C 32 from rfl,
    PowerSeries.coeff_C_mul,Qbl,Qcm,PowerSeries.coeff_mk]
   ring
private lemma Qoz :
 16*PowerSeries.X*Qcm^2 -
  (1+20*PowerSeries.X-8*PowerSeries.X^2)*Qcm+(1+PowerSeries.X)^3=0:=by
 refine Qef (c:=64) (by norm_num) ?_
 set P:PowerSeries ℚ:=1+20*PowerSeries.X-8*PowerSeries.X^2
 have h_id:(PowerSeries.C (64:ℚ))*PowerSeries.X *
  (16*PowerSeries.X*Qcm^2-P*Qcm+(1+PowerSeries.X)^3) =
  (32*PowerSeries.X*Qcm)^2-2*P*(32*PowerSeries.X*Qcm) +
    64*PowerSeries.X*(1+PowerSeries.X)^3:=by
  change (64:PowerSeries ℚ)*PowerSeries.X*_=_
  ring
 rw [h_id,Qmf]
 have h_diff:(P-(1-8*PowerSeries.X)*Qbo)^2 -
  2*P*(P-(1-8*PowerSeries.X)*Qbo)+64*PowerSeries.X*(1+PowerSeries.X)^3 =
  -P^2+(1-8*PowerSeries.X)^2*Qbo^2+64*PowerSeries.X*(1+PowerSeries.X)^3:=by
  ring
 rw [h_diff,Qjl]
 dsimp only [P]
 ring
private lemma Qro:PowerSeries.constantCoeff Qcm=1:=by
 rw [←PowerSeries.coeff_zero_eq_constantCoeff,Qcm,PowerSeries.coeff_mk]
 have hc1R:PowerSeries.coeff 1 Qbo=-4:=by
  have hC2_0:PowerSeries.coeff 0 C2=1:=by
   rw [PowerSeries.coeff_zero_eq_constantCoeff]
   have:=congrArg PowerSeries.constantCoeff Qq0
   simpa using this
  rw [Qbo, map_sub,PowerSeries.coeff_one,if_neg (by omega),zero_sub,
   show (4:PowerSeries ℚ)*PowerSeries.X*C2=PowerSeries.C 4*(PowerSeries.X*C2) from by
    rw [mul_assoc,(map_ofNat PowerSeries.C 4).symm],
   PowerSeries.coeff_C_mul,Qbl,hC2_0]
  norm_num
 have h1:PowerSeries.coeff 1 ((1-8*PowerSeries.X)*Qbo)=-12:=by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
   PowerSeries.coeff i (1-8*PowerSeries.X)*PowerSeries.coeff j Qbo),
   Finset.sum_range_succ,Finset.sum_range_one]
  have h0:PowerSeries.coeff 0 (1-8*PowerSeries.X:PowerSeries ℚ)=1:=by
   rw [PowerSeries.coeff_zero_eq_constantCoeff,map_sub,map_one,map_mul,
    PowerSeries.constantCoeff_X,mul_zero,sub_zero]
  have h1c:PowerSeries.coeff 1 (1-8*PowerSeries.X:PowerSeries ℚ)=-8:=by
   rw [map_sub,PowerSeries.coeff_one,if_neg one_ne_zero,zero_sub,
    (map_ofNat PowerSeries.C 8).symm,PowerSeries.coeff_C_mul,PowerSeries.coeff_X]
   simp
  rw [h0,h1c,PowerSeries.coeff_zero_eq_constantCoeff,Qgq,hc1R]
  norm_num
 change (PowerSeries.coeff 1 (1+20*PowerSeries.X-8*PowerSeries.X^2-(1-8*PowerSeries.X)*Qbo))/ 32=1
 rw [map_sub, map_sub,map_add,PowerSeries.coeff_one,if_neg one_ne_zero,zero_add,
  (map_ofNat PowerSeries.C 20).symm,PowerSeries.coeff_C_mul,PowerSeries.coeff_X,
  show (8:PowerSeries ℚ)*PowerSeries.X^2=PowerSeries.C 8*(PowerSeries.X*PowerSeries.X) from by
   rw [pow_two,(map_ofNat PowerSeries.C 8).symm],
  PowerSeries.coeff_C_mul,Qbl,PowerSeries.coeff_X,h1]
 norm_num
private noncomputable def uP:Polynomial ℚ:=Polynomial.X
private noncomputable def uS:PowerSeries (Polynomial ℚ):=PowerSeries.C uP
private noncomputable def xS:PowerSeries (Polynomial ℚ):=PowerSeries.X
private lemma Qkf:Qbf uS=1:=by
 rw [uS,Ql1]
 simp [uP]
private lemma Qng:Qbf xS=PowerSeries.X:=Qol
private noncomputable def Qbr:PowerSeries (Polynomial ℚ) :=
 let R_p:=Qbw Qbo
 let α_p:=PowerSeries.C (Polynomial.C (1/ 4:ℚ))*(3+R_p)
 let β_p:=PowerSeries.C (Polynomial.C (1/ 2:ℚ))*(1+4*xS-R_p)
 let t_sub:=PowerSeries.C (Polynomial.C (1/ 4:ℚ))*β_p*uS
 let C_p:=(Qbw Qig).subst t_sub
 let S_p:=1-2*t_sub*C_p
 (1 - α_p*uS)*S_p-(1+(xS-1)*uS)
private lemma Qfq :
 let R_p:=Qbw Qbo
 let α_p:=PowerSeries.C (Polynomial.C (1/ 4:ℚ))*(3+R_p)
 let β_p:=PowerSeries.C (Polynomial.C (1/ 2:ℚ))*(1+4*xS-R_p)
 Qbf Qbr=0 ∧
 PowerSeries.constantCoeff Qbr=0 ∧
 (Qbr+(1+(xS-1)*uS))^2=(1 - α_p*uS)^2*(1 - β_p*uS):=by
 set R_p:=Qbw Qbo
 set α_p:=PowerSeries.C (Polynomial.C (1/ 4:ℚ))*(3+R_p)
 set β_p:=PowerSeries.C (Polynomial.C (1/ 2:ℚ))*(1+4*xS-R_p)
 set t_sub:=PowerSeries.C (Polynomial.C (1/ 4:ℚ))*β_p*uS
 set C_p:=(Qbw Qig).subst t_sub
 set S_p:=1-2*t_sub*C_p
 have hR_const:PowerSeries.constantCoeff R_p=1:=by
  dsimp only [R_p]
  rw [Qbw,Qc2,Qgq,map_one]
 have ht_const:PowerSeries.constantCoeff t_sub=0:=by
  simp [t_sub,β_p,xS,hR_const]
 have hS_const:PowerSeries.constantCoeff S_p=1:=by
  dsimp only [S_p]
  rw [map_sub,map_one,map_mul,map_mul,ht_const,mul_zero,zero_mul,sub_zero]
 have hhas:PowerSeries.HasSubst t_sub:=PowerSeries.HasSubst.of_constantCoeff_zero' ht_const
 have hcat_p:Qbw Qig=1+xS*(Qbw Qig)^2:=by
  have:=congrArg Qbw Qom
  simpa [Qbw,xS,Qlu] using this
 have hC_p:C_p=1+t_sub*C_p^2:=by
  have:=congrArg (PowerSeries.substAlgHom hhas) hcat_p
  rw [map_add,map_one,map_mul,map_pow,xS,PowerSeries.substAlgHom_X,
   PowerSeries.coe_substAlgHom] at this
  simpa [C_p,mul_assoc] using this
 have hS_sq:S_p^2=1 - β_p*uS:=by
  have h4:4*t_sub=β_p*uS:=by
   have h4c:(4:PowerSeries (Polynomial ℚ))*PowerSeries.C (Polynomial.C (1/ 4:ℚ))=1:=by
    rw [(map_ofNat (PowerSeries.C.comp Polynomial.C) 4).symm]
    change PowerSeries.C (Polynomial.C 4)*PowerSeries.C (Polynomial.C (1/ 4:ℚ))=1
    rw [←map_mul,← map_mul]
    norm_num
   dsimp only [t_sub]
   rw [←mul_assoc,← mul_assoc,h4c,one_mul]
  have hsub:C_p-t_sub*C_p^2=1:=by
   calc C_p-t_sub*C_p^2=(1+t_sub*C_p^2)-t_sub*C_p^2:=by rw [←hC_p]
    _=1:=by ring
  calc S_p^2=1-4*t_sub*(C_p-t_sub*C_p^2):=by
        simp only [S_p]; ring
   _=1-4*t_sub:=by rw [hsub,mul_one]
   _=1 - β_p*uS:=by rw [h4]
 have heval_S:Qbf S_p=PowerSeries.C (1/ 2:ℚ)*(1+Qbo):=by
  have hev_sq:(Qbf S_p)^2=(PowerSeries.C (1/ 2:ℚ)*(1+Qbo))^2:=by
   rw [←map_pow,hS_sq]
   simp only [map_sub,map_one,map_mul,map_add,map_ofNat,Qkf,mul_one,β_p,xS,R_p]
   rw [Qho,Ql1,Qol]
   simp only [Polynomial.eval_C]
   have h_alg:(PowerSeries.C (1/ 2:ℚ)*(1+Qbo))^2 =
    PowerSeries.C (1/ 4:ℚ)*(1+2*Qbo+Qbo^2):=by
    rw [mul_pow,← map_pow]; ring
   rw [h_alg,Qjl]
   change 1-PowerSeries.C (1/ 2:ℚ)*(1+4*PowerSeries.X-Qbo) =
    PowerSeries.C (1/ 4:ℚ)*(1+2*Qbo+(1-8*PowerSeries.X))
   have h_one_sub:(1:PowerSeries ℚ)-PowerSeries.C (1/ 2:ℚ)=PowerSeries.C (1/ 2:ℚ):=by
    rw [show (1:PowerSeries ℚ)=PowerSeries.C 1 from rfl,← map_sub]; norm_num
   have h12:PowerSeries.C (1/ 2:ℚ)=PowerSeries.C (1/ 4:ℚ)*2:=by
    rw [←map_ofNat PowerSeries.C 2,← map_mul]; norm_num
   calc (1 : PowerSeries ℚ)-PowerSeries.C (1/ 2:ℚ)*(1+4*PowerSeries.X-Qbo)
    = ((1:PowerSeries ℚ)-PowerSeries.C (1/ 2:ℚ)) -
        PowerSeries.C (1/ 2:ℚ)*(4*PowerSeries.X-Qbo):=by ring
    _ = PowerSeries.C (1/ 2:ℚ)-PowerSeries.C (1/ 2:ℚ)*(4*PowerSeries.X-Qbo):=by
        rw [h_one_sub]
    _ = PowerSeries.C (1/ 4:ℚ)*(1+2*Qbo+(1-8*PowerSeries.X)):=by
        rw [h12]; ring
  have hmul0:(Qbf S_p+PowerSeries.C (1/ 2:ℚ)*(1+Qbo)) *
   (Qbf S_p-PowerSeries.C (1/ 2:ℚ)*(1+Qbo))=0:=by
   linear_combination hev_sq
  have hconst_S:PowerSeries.constantCoeff (Qbf S_p)=1:=by
   rw [Qbf,Qc2,hS_const,map_one]
  have hconst_sum:PowerSeries.constantCoeff (Qbf S_p+PowerSeries.C (1/ 2:ℚ)*(1+Qbo))≠0:=by
   simp only [map_add,map_mul,map_one,hconst_S,PowerSeries.constantCoeff_C,Qgq]
   norm_num
  exact sub_eq_zero.mp (Qbk hconst_sum hmul0)
 have hJ_unfold:Qbr=(1 - α_p*uS)*S_p-(1+(xS-1)*uS):=rfl
 have heval_N:Qbf Qbr=0:=by
  rw [hJ_unfold,map_sub,map_mul,heval_S]
  simp only [map_sub,map_add,map_one,map_mul,map_ofNat,Qkf,Qng,
   mul_one,α_p,R_p,Ql1,Polynomial.eval_C,Qho]
  have h14:PowerSeries.C (1/ 4:ℚ)*PowerSeries.C (1/ 2:ℚ)=PowerSeries.C (1/ 8:ℚ):=by
   rw [←map_mul]; norm_num
  have h12:PowerSeries.C (1/ 2:ℚ)=PowerSeries.C (1/ 8:ℚ)*4:=by
   rw [←map_ofNat PowerSeries.C 4,← map_mul]; norm_num
  have hX:PowerSeries.X=PowerSeries.C (1/ 8:ℚ)*(8*PowerSeries.X):=by
   rw [←mul_assoc,← map_ofNat PowerSeries.C 8,← map_mul]; norm_num
  have hsq:Qbo*Qbo=1-8*PowerSeries.X:=by rw [←pow_two,Qjl]
  calc (1 - PowerSeries.C (1/ 4:ℚ)*(3+Qbo))*(PowerSeries.C (1/ 2:ℚ)*(1+Qbo)) -
        (1+(PowerSeries.X-1))
   = (PowerSeries.C (1/ 2:ℚ)*(1+Qbo) -
       (PowerSeries.C (1/ 4:ℚ)*PowerSeries.C (1/ 2:ℚ))*(3+Qbo)*(1+Qbo)) -
       PowerSeries.X:=by ring
   _ = PowerSeries.C (1/ 8:ℚ)*(4*(1+Qbo)-(3+Qbo)*(1+Qbo)-8*PowerSeries.X):=by
       rw [h14]
       conv_lhs=>rw [h12,hX]
       ring
   _=PowerSeries.C (1/ 8:ℚ)*(1-Qbo*Qbo-8*PowerSeries.X):=by ring
   _=PowerSeries.C (1/ 8:ℚ)*(1-(1-8*PowerSeries.X)-8*PowerSeries.X):=by rw [hsq]
   _=0:=by ring
 have hconst_N:PowerSeries.constantCoeff Qbr=0:=by
  have hc4p:Polynomial.C (1/ 4:ℚ)*((3:Polynomial ℚ)+1)=1:=by
   rw [show (3:Polynomial ℚ)+1=Polynomial.C 4 from by
    rw [←map_ofNat Polynomial.C 3,← map_one Polynomial.C,← map_add]; norm_num,
    ← map_mul]
   norm_num
  rw [hJ_unfold,map_sub,map_mul,hS_const,mul_one]
  simp only [map_sub,map_add,map_one,map_mul,map_ofNat,PowerSeries.constantCoeff_C,
   xS,PowerSeries.constantCoeff_X,uS,α_p,hR_const,hc4p]
  ring
 have hsq_N:(Qbr+(1+(xS-1)*uS))^2=(1 - α_p*uS)^2*(1 - β_p*uS):=by
  have h_eq:Qbr+(1+(xS-1)*uS)=(1 - α_p*uS)*S_p:=by
   dsimp only [Qbr]; ring
  rw [h_eq,mul_pow,hS_sq]
 exact ⟨heval_N,hconst_N,hsq_N⟩
private noncomputable def Qbv:PowerSeries (Polynomial ℚ) :=
 PowerSeries.mk fun n =>
  Polynomial.C (1/ 2:ℚ)*((PowerSeries.coeff n Qbr)/ (uP-1))
private lemma Qmi:2*(uS-1)*Qbv=Qbr:=by
 refine PowerSeries.ext fun n=>?_
 have h_ev1:Polynomial.eval 1 (PowerSeries.coeff n Qbr)=0:=by
  have:=congrArg (PowerSeries.coeff n) Qfq.1
  simpa [Qbf,PowerSeries.coeff_map] using this
 have h_dvd:(uP-1)∣PowerSeries.coeff n Qbr:=by
  simpa [uP] using (Polynomial.dvd_iff_isRoot).mpr h_ev1
 have hne:uP-1≠0:=by
  intro h
  have:=congrArg (Polynomial.eval 0) h
  simp [uP] at this
 have h_mul:(uP-1)*(PowerSeries.coeff n Qbr/ (uP-1)) =
  PowerSeries.coeff n Qbr :=
  EuclideanDomain.mul_div_cancel' hne h_dvd
 rw [mul_assoc,uS,show (1:PowerSeries (Polynomial ℚ))=PowerSeries.C 1 from rfl,
  ← map_sub,(map_ofNat PowerSeries.C 2).symm,
  ← mul_assoc,← map_mul,PowerSeries.coeff_C_mul,Qbv,PowerSeries.coeff_mk]
 have h2c:(2:Polynomial ℚ)*Polynomial.C (1/ 2:ℚ)=1:=by
  rw [←map_ofNat Polynomial.C 2,← map_mul]; norm_num
 calc ((2:Polynomial ℚ)*(uP-1))*(Polynomial.C (1/ 2:ℚ)*(PowerSeries.coeff n Qbr/ (uP-1)))
  = ((2:Polynomial ℚ)*Polynomial.C (1/ 2:ℚ)) *
      ((uP-1)*(PowerSeries.coeff n Qbr/ (uP-1))):=by ring
  _=1*PowerSeries.coeff n Qbr:=by rw [h2c,h_mul]
  _=PowerSeries.coeff n Qbr:=one_mul _
private lemma Qj6:PowerSeries.constantCoeff Qbv=0:=by
 have h0:=congrArg PowerSeries.constantCoeff Qmi
 rw [map_mul,map_mul,Qfq.2.1] at h0
 have hne:(2:Polynomial ℚ)*(uP-1)≠0:=by
  intro h
  have:=congrArg (Polynomial.eval 0) h
  simp [uP] at this
 simp only [uS,map_sub,PowerSeries.constantCoeff_C,map_one,map_ofNat] at h0
 exact (mul_eq_zero.mp h0).resolve_left hne
private lemma Qlf :
 (uS - 1)*Qbv^2+(1+(xS-1)*uS)*Qbv +
   xS*uS*(Qbw Qcm*uS-1)=0:=by
 set R_p:=Qbw Qbo
 set α_p:=PowerSeries.C (Polynomial.C (1/ 4:ℚ))*(3+R_p)
 set β_p:=PowerSeries.C (Polynomial.C (1/ 2:ℚ))*(1+4*xS-R_p)
 set d_p:=Qbw Qcm
 have hR_sq:R_p^2=1-8*xS:=by
  have:=congrArg Qbw Qjl
  rw [map_pow,map_sub,map_one,map_mul,map_ofNat,Qlu] at this
  exact this
 have hd_mul:32*xS*d_p=1+20*xS-8*xS^2-(1-8*xS)*R_p:=by
  have:=congrArg Qbw Qmf
  simp only [map_sub,map_add,map_one,map_mul,map_pow,map_ofNat,Qlu] at this
  dsimp only [xS,d_p,R_p]
  exact this
 have h_num_sq:=Qfq.2.2
 rw [←Qmi] at h_num_sq
 have h_lhs:(2*(uS-1)*Qbv+(1+(xS-1)*uS))^2 -
  (1 - α_p*uS)^2*(1 - β_p*uS)=0:=sub_eq_zero.mpr h_num_sq
 have h_poly:(1+(xS-1)*uS)^2-(1 - α_p*uS)^2*(1 - β_p*uS) =
  4*(uS-1)*xS*uS*(d_p*uS-1):=by
  have h4_eq:(4:PowerSeries (Polynomial ℚ))=PowerSeries.C (Polynomial.C 4) :=
   (map_ofNat (PowerSeries.C.comp Polynomial.C) 4).symm
  have h2_eq:(2:PowerSeries (Polynomial ℚ))=PowerSeries.C (Polynomial.C 2) :=
   (map_ofNat (PowerSeries.C.comp Polynomial.C) 2).symm
  have h32_eq:(32:PowerSeries (Polynomial ℚ))=PowerSeries.C (Polynomial.C 32) :=
   (map_ofNat (PowerSeries.C.comp Polynomial.C) 32).symm
  have h32:PowerSeries.C (Polynomial.C (32:ℚ)) *
   ((1+(xS-1)*uS)^2-(1 - α_p*uS)^2*(1 - β_p*uS) -
    4*(uS-1)*xS*uS*(d_p*uS-1))=0:=by
   have hα:4*α_p=3+R_p:=by
    simp only [α_p]; rw [h4_eq,← mul_assoc,← map_mul,← map_mul]; norm_num
   have hβ:2*β_p=1+4*xS-R_p:=by
    simp only [β_p]; rw [h2_eq,← mul_assoc,← map_mul,← map_mul]; norm_num
   have h_exp:PowerSeries.C (Polynomial.C (32:ℚ)) *
    ((1+(xS-1)*uS)^2-(1 - α_p*uS)^2*(1 - β_p*uS) -
     4*(uS-1)*xS*uS*(d_p*uS-1)) =
    32*(1+(xS-1)*uS)^2-(4-(4*α_p)*uS)^2*(2-(2*β_p)*uS) -
     4*(uS-1)*uS*(32*xS*d_p*uS-32*xS):=by
    rw [←h32_eq]; ring
   rw [h_exp,hα,hβ,hd_mul]
   linear_combination (-uS^3*R_p+6*uS^2-(5-4*xS)*uS^3)*hR_sq
  have h_diff0:=congrArg (PowerSeries.C (Polynomial.C (1/ 32:ℚ))*·) h32
  have h_canc:PowerSeries.C (Polynomial.C (1/ 32:ℚ))*PowerSeries.C (Polynomial.C (32:ℚ))=1:=by
   rw [←map_mul,← map_mul]; norm_num
  rw [←mul_assoc,h_canc,one_mul,mul_zero] at h_diff0
  exact sub_eq_zero.mp h_diff0
 have h4_mul:4*(uS-1) *
  ((uS-1)*Qbv^2+(1+(xS-1)*uS)*Qbv+xS*uS*(d_p*uS-1))=0:=by
  calc 4 * (uS-1) *
        ((uS-1)*Qbv^2+(1+(xS-1)*uS)*Qbv+xS*uS*(d_p*uS-1))
   = (2*(uS-1)*Qbv+(1+(xS-1)*uS))^2 -
       ((1+(xS-1)*uS)^2-4*(uS-1)*xS*uS*(d_p*uS-1)):=by ring
   _ = (2*(uS-1)*Qbv+(1+(xS-1)*uS))^2-(1 - α_p*uS)^2*(1 - β_p*uS):=by
         rw [←h_poly]; ring
   _=0:=h_lhs
 refine Qbk ?_ h4_mul
 simp only [uS,map_mul,map_sub,PowerSeries.constantCoeff_C,map_one,map_ofNat]
 intro h
 have:=congrArg (Polynomial.eval 0) h
 norm_num [uP] at this
private lemma Qj1:Qbf Qbv=1-Qcm:=by
 have h:=congrArg Qbf Qlf
 simp only [map_add,map_mul,map_pow,map_sub,map_one,map_zero,Qkf,Qng,
  Qho,sub_self,zero_mul,zero_add,mul_one] at h
 have h2:PowerSeries.C (1:ℚ)*PowerSeries.X*(Qbf Qbv-(1-Qcm))=0:=by
  simpa using show PowerSeries.X*(Qbf Qbv-(1-Qcm))=0 by linear_combination h
 exact sub_eq_zero.mp (Qef one_ne_zero h2)
private noncomputable def Qcq:PowerSeries (Polynomial ℚ) :=
 PowerSeries.mk fun n =>
  ∑ s∈Finset.range (n+1),Polynomial.C ((Qe n).2 s:ℚ)*uP^s
private noncomputable def Qbb:PowerSeries (Polynomial ℚ) :=
 PowerSeries.mk fun n =>
  ∑ s∈Finset.range (n+1),Polynomial.C ((Qe n).1 s:ℚ)*uP^s
private lemma Qct (n s:ℕ) :
 Polynomial.coeff (PowerSeries.coeff n Qcq) s=((Qe n).2 s:ℚ):=by
 rw [Qcq,PowerSeries.coeff_mk,Polynomial.finsetSum_coeff]
 simp only [uP,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero]
 by_cases hs:s< n+1
 · rw [Finset.sum_eq_single s]
   · simp
   · intro b _ hne; simp [hne.symm]
   · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
 · rw [Finset.sum_eq_zero]
   · rw [(Qf3 (by omega)).2,Nat.cast_zero]
   · intro b hb
     rw [Finset.mem_range] at hb
     simp [show s≠b by omega]
private lemma Qb4 (n s:ℕ) :
 Polynomial.coeff (PowerSeries.coeff n Qbb) s=((Qe n).1 s:ℚ):=by
 rw [Qbb,PowerSeries.coeff_mk,Polynomial.finsetSum_coeff]
 simp only [uP,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero]
 by_cases hs:s< n+1
 · rw [Finset.sum_eq_single s]
   · simp
   · intro b _ hne; simp [hne.symm]
   · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
 · rw [Finset.sum_eq_zero]
   · rw [(Qf3 (by omega)).1,Nat.cast_zero]
   · intro b hb
     rw [Finset.mem_range] at hb
     simp [show s≠b by omega]
private lemma Qe6 (n:ℕ) :
 PowerSeries.coeff n (Qbf Qcq)=(Nat.card {perm:Equiv.Perm (Fin n) // AvoidsPattern perm ![1,3,4,2]}:ℚ):=by
 rw [Qbf,PowerSeries.coeff_map,Qcq,PowerSeries.coeff_mk,Polynomial.coe_evalRingHom,
  Polynomial.eval_finsetSum]
 simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
  uP,one_pow,mul_one]
 rw [←Nat.cast_sum,← Qh0,Nat.card_congr (Qoe n)]
private lemma Qes:PowerSeries.constantCoeff Qbb=0:=by
 rw [←PowerSeries.coeff_zero_eq_constantCoeff]
 ext s
 rw [Qb4]
 simp [Qe]
private lemma Qon:Qcq=1+Qcq*Qbb:=by
 ext n s
 rcases n with _ | _ | n
 · rw [map_add, PowerSeries.coeff_one,if_pos rfl,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
     PowerSeries.coeff i Qcq*PowerSeries.coeff j Qbb),
    Finset.sum_range_one,PowerSeries.coeff_zero_eq_constantCoeff,
    Qes,mul_zero,add_zero,← PowerSeries.coeff_zero_eq_constantCoeff,
    Qct,Polynomial.coeff_one]
   simp [Qe]
 · rw [map_add, PowerSeries.coeff_one,if_neg (by omega),zero_add,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
     PowerSeries.coeff i Qcq*PowerSeries.coeff j Qbb),
    Finset.sum_range_succ,Finset.sum_range_one,Polynomial.coeff_add,
    Qct,Polynomial.coeff_zero,zero_add,Polynomial.coeff_add,
    Polynomial.coeff_mul,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
     Polynomial.coeff (PowerSeries.coeff 0 Qcq) i*Polynomial.coeff (PowerSeries.coeff 1 Qbb) j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
     Polynomial.coeff (PowerSeries.coeff 1 Qcq) i*Polynomial.coeff (PowerSeries.coeff 0 Qbb) j)]
   simp only [Qct,Qb4]
   have h01:(Qe 1).2 s=(if s=1 then 1 else 0)∧(Qe 1).1 s=(if s=1 then 1 else 0):=by
    unfold Qe; exact ⟨rfl,rfl⟩
   have h1_ind:∀ t,(Qe 1).1 t=if t=1 then 1 else 0:=fun t=>by unfold Qe; rfl
   have h00:∀ t,(Qe 0).1 t=0∧(Qe 0).2 t=(if t=0 then 1 else 0):=fun t=>by
    unfold Qe; exact ⟨rfl,rfl⟩
   simp only [h01,h1_ind,h00,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_zero,
    Finset.sum_const_zero,add_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_range,Nat.zero_lt_succ,↓reduceIte,Nat.sub_zero]
 · rw [map_add, PowerSeries.coeff_one,if_neg (by omega),zero_add,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
     PowerSeries.coeff i Qcq*PowerSeries.coeff j Qbb),
    Polynomial.finsetSum_coeff,Qct,Qfv]
   have h_mul_c:∀ m,Polynomial.coeff (PowerSeries.coeff m Qcq*PowerSeries.coeff (n+2-m) Qbb) s =
    ∑ t∈Finset.range (s+1),((Qe m).2 t:ℚ)*((Qe (n+2-m)).1 (s-t):ℚ):=by
    intro m
    rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
     Polynomial.coeff (PowerSeries.coeff m Qcq) i*Polynomial.coeff (PowerSeries.coeff (n+2-m) Qbb) j)]
    simp only [Qct,Qb4]
   simp_rw [h_mul_c]
   rw [show (n+1+1).succ=n+3 from rfl,
    ← Nat.Ico_zero_eq_range (a:=n+3),
    Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+3),
    Finset.sum_Ico_succ_top (by omega:1≤ n+2)]
   have hm0:(∑ t∈Finset.range (s+1),((Qe 0).2 t:ℚ)*((Qe (n+2-0)).1 (s-t):ℚ)) =
    ((Qe (n+2)).1 s:ℚ):=by
    have h0:∀ t,(Qe 0).2 t=if t=0 then 1 else 0:=fun t=>by unfold Qe; rfl
    simp [h0]
   have hmt:(∑ t∈Finset.range (s+1),((Qe (n+2)).2 t:ℚ)*((Qe (n+2-(n+2))).1 (s-t):ℚ))=0:=by
    have h0:∀ u,(Qe 0).1 u=0:=fun u=>by unfold Qe; rfl
    simp [h0]
   rw [hm0,hmt,add_zero]
   push_cast
   ring_nf
private lemma Qq8 :
 (uS-1)*(Qbb-xS*uS)=xS*uS^2*Qcq*(Qbb-Qbw (Qbf Qbb)):=by
 ext n s
 rcases n with _ | _ | n
 · simp only [PowerSeries.coeff_zero_eq_constantCoeff,map_mul,map_sub,Qes,xS,
    PowerSeries.constantCoeff_X,zero_mul,sub_self,mul_zero]
 · have hc1_J:PowerSeries.coeff 1 Qbb=uP:=by
    ext t
    rw [Qb4]
    have h1:(Qe 1).1 t=if t=1 then 1 else 0:=by unfold Qe; rfl
    rw [h1]
    simp [uP,Polynomial.coeff_X,eq_comm]
   have hev0:PowerSeries.constantCoeff (Qbf Qbb)=0:=by
    rw [Qbf,Qc2,Qes,map_zero]
   rw [uS,show (1:PowerSeries (Polynomial ℚ))=PowerSeries.C 1 from rfl,← map_sub,
    PowerSeries.coeff_C_mul,map_sub,hc1_J,xS,mul_comm PowerSeries.X _,
    Qht,PowerSeries.coeff_C,if_pos rfl,sub_self,mul_zero,
    mul_assoc PowerSeries.X,mul_assoc PowerSeries.X,Qbl,
    PowerSeries.coeff_zero_eq_constantCoeff,
    map_mul,map_mul,map_sub,Qes,Qbw,Qc2,
    hev0,map_zero,sub_self,mul_zero]
 · have h_px : ∀ (p:Polynomial ℚ) (t:ℕ),
    (Polynomial.X*p).coeff t=if t=0 then 0 else p.coeff (t-1):=by
    intro p t
    rcases t with _ | t<;> simp [Polynomial.coeff_X_mul]
   have h_lhs:Polynomial.coeff (PowerSeries.coeff (n+2) ((uS-1)*(Qbb-xS*uS))) s =
    (if s=0 then 0 else ((Qe (n+2)).1 (s-1):ℚ))-((Qe (n+2)).1 s:ℚ):=by
    rw [uS,show (1:PowerSeries (Polynomial ℚ))=PowerSeries.C 1 from rfl,← map_sub,
     PowerSeries.coeff_C_mul,map_sub,xS,mul_comm PowerSeries.X _,
     Qht,PowerSeries.coeff_C,if_neg (by omega),sub_zero,
     sub_mul,one_mul,Polynomial.coeff_sub,uP,h_px,
     Qb4,Qb4]
   have h_rhs : Polynomial.coeff (PowerSeries.coeff (n+2) (xS*uS^2*Qcq*(Qbb-Qbw (Qbf Qbb)))) s =
    if s < 2 then 0 else
     ∑ m ∈ Finset.range (n+2),∑ t∈Finset.range (s-1),
       ((Qe m).2 t:ℚ) *
         (((Qe (n+1-m)).1 (s-2-t):ℚ) -
           if s-2-t=0 then∑u∈Finset.range (n+2-m),((Qe (n+1-m)).1 u:ℚ) else 0):=by
    rw [mul_assoc xS,mul_assoc xS,xS,Qbl,mul_assoc (uS^2),
     show uS^2=PowerSeries.C (uP^2) from by rw [uS,map_pow],
     PowerSeries.coeff_C_mul,show uP^2=Polynomial.X^2 from rfl,
     Polynomial.coeff_X_pow_mul']
    by_cases hs2:s< 2
    · rw [if_neg (by omega),if_pos hs2]
    · rw [if_pos (by omega),if_neg hs2]
      rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
       PowerSeries.coeff i Qcq*PowerSeries.coeff j (Qbb-Qbw (Qbf Qbb))),
       Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun m hm=>?_
      rw [Finset.mem_range] at hm
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
       Polynomial.coeff (PowerSeries.coeff m Qcq) i *
        Polynomial.coeff (PowerSeries.coeff (n+1-m) (Qbb-Qbw (Qbf Qbb))) j),
       show (s-2).succ=s-1 by omega]
      refine Finset.sum_congr rfl fun t ht=>?_
      rw [Qct,map_sub,Polynomial.coeff_sub,Qb4]
      congr 1
      rw [Qbw,PowerSeries.coeff_map,Polynomial.coeff_C]
      congr 1
      rw [Qbf,PowerSeries.coeff_map,Qbb,PowerSeries.coeff_mk,Polynomial.coe_evalRingHom,
       Polynomial.eval_finsetSum]
      simp [uP]
      rw [show n+1-m+1=n+2-m by omega]
   rw [h_lhs,h_rhs]
   rcases s with _ | _ | s
   · simp [Qb2]
   · simp [Qb2]
   · simp only [Nat.add_eq_zero_iff, one_ne_zero,and_false,↓reduceIte,
      show s+1+1-1=s+1 by omega,show ¬ s+1+1< 2 by omega]
     have h_prev:((Qe (n+2)).1 (s+1):ℚ) =
      if s = 0 then 0 else
       ∑ m∈Finset.range (n+1),∑ t∈Finset.range s,
         ((Qe m).2 t:ℚ)*∑ u∈Finset.Ico (s-t) (n+2-m),((Qe (n+1-m)).1 u:ℚ):=by
      rw [Qb2]
      rcases s with _ | s
      · simp
      · simp [show ¬ s+2< 2 by omega]
        push_cast
        refine Finset.sum_congr rfl fun m _=>Finset.sum_congr rfl fun t _=>?_
        congr 2
        ext u
        simp [Finset.mem_Ico]
        omega
     rw [h_prev,Qb2]
     simp only [show ¬ s+1+1< 2 by omega,↓reduceIte,
      show ∀ t,s+1+1-2-t=s-t by intro t; omega,
      show ∀ t,s+1+1-t-1=s+1-t by intro t; omega,
      show s+1+1-1=s+1 by omega]
     have h_drop_top:(∑ m∈Finset.range (n+2),∑ t∈Finset.range (s+1),
      ((Qe m).2 t:ℚ) *
        (((Qe (n+1-m)).1 (s-t):ℚ) -
          if s-t=0 then∑u∈Finset.range (n+2-m),((Qe (n+1-m)).1 u:ℚ) else 0)) =
      ∑ m ∈ Finset.range (n+1),∑ t∈Finset.range (s+1),
        ((Qe m).2 t:ℚ) *
          (((Qe (n+1-m)).1 (s-t):ℚ) -
            if s-t=0 then∑u∈Finset.range (n+2-m),((Qe (n+1-m)).1 u:ℚ) else 0):=by
      rw [Finset.sum_range_succ]
      have h0_dp:∀ u,(Qe 0).1 u=0:=fun u=>by unfold Qe; rfl
      simp [h0_dp]
     rw [h_drop_top]
     have hz0:∀ k,(Qe k).1 0=0:=by
      intro k
      rcases k with _ | _ | k
      · unfold Qe; rfl
      · unfold Qe; rfl
      · rw [Qb2]; simp
     rcases s with _ | s
     · simp [hz0]
       refine Finset.sum_congr rfl fun m hm=>?_
       rw [Finset.mem_range] at hm
       congr 1
       rw [←Nat.Ico_zero_eq_range (a:=n+2-m),
        Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+2-m),hz0,Nat.cast_zero,zero_add]
     · simp only [Nat.succ_ne_zero,↓reduceIte]
       push_cast
       rw [←Finset.sum_sub_distrib]
       refine Finset.sum_congr rfl fun m hm=>?_
       rw [Finset.mem_range] at hm
       rw [Finset.sum_range_succ _ (s+1),Finset.sum_range_succ _ (s+1)]
       simp_rw [Finset.sum_range_succ _ s]
       have h_mid:(∑ x∈Finset.range s,
        ((Qe m).2 x:ℚ)*∑ u∈Finset.Ico (s+1-x) (n+2-m),((Qe (n+1-m)).1 u:ℚ)) -
        (∑ x∈Finset.range s,
        ((Qe m).2 x:ℚ)*∑ u∈Finset.Ico (s+2-x) (n+2-m),((Qe (n+1-m)).1 u:ℚ)) =
        ∑ x ∈ Finset.range s,
          ((Qe m).2 x:ℚ) *
            (((Qe (n+1-m)).1 (s+1-x):ℚ)-0):=by
        rw [←Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx=>?_
        rw [Finset.mem_range] at hx
        rw [←mul_sub,sub_zero]
        congr 1
        by_cases hbound:s+1-x< n+2-m
        · rw [Finset.sum_eq_sum_Ico_succ_bot hbound]
          simp [show s+1-x+1=s+2-x by omega]
        · have he1:Finset.Ico (s+1-x) (n+2-m)=∅:=Finset.Ico_eq_empty (by omega)
          have he2:Finset.Ico (s+2-x) (n+2-m)=∅:=Finset.Ico_eq_empty (by omega)
          have hz:(Qe (n+1-m)).1 (s+1-x)=0 :=
           (Qf3 (by omega)).1
          rw [he1,he2,hz]; simp
       have h_mid_zero:(∑ x∈Finset.range s,((Qe m).2 x:ℚ) *
        (((Qe (n+1-m)).1 (s+1-x):ℚ) -
          if s+1-x=0 then∑u∈Finset.range (n+2-m),((Qe (n+1-m)).1 u:ℚ) else 0)) =
        ∑ x∈Finset.range s,((Qe m).2 x:ℚ)*(((Qe (n+1-m)).1 (s+1-x):ℚ)-0):=by
        refine Finset.sum_congr rfl fun x hx=>?_
        rw [Finset.mem_range] at hx
        rw [if_neg (by omega)]
       have h_tail_eq :
        ((Qe m).2 s:ℚ)*∑ u∈Finset.Ico 1 (n+2-m),((Qe (n+1-m)).1 u:ℚ) -
        (((Qe m).2 s:ℚ)*∑ u∈Finset.Ico 2 (n+2-m),((Qe (n+1-m)).1 u:ℚ) +
         ((Qe m).2 (s+1):ℚ)*∑ u∈Finset.Ico 1 (n+2-m),((Qe (n+1-m)).1 u:ℚ)) =
        ((Qe m).2 s:ℚ)*((Qe (n+1-m)).1 1:ℚ) +
        ((Qe m).2 (s+1):ℚ)*(((Qe (n+1-m)).1 0:ℚ) -
          ∑ u∈Finset.range (n+2-m),((Qe (n+1-m)).1 u:ℚ)):=by
        have h01_m:1< n+2-m →
         ∑ u∈Finset.Ico 1 (n+2-m),((Qe (n+1-m)).1 u:ℚ) =
           ((Qe (n+1-m)).1 1:ℚ)+∑ u∈Finset.Ico 2 (n+2-m),((Qe (n+1-m)).1 u:ℚ):=by
         intro h1
         simpa using Finset.sum_eq_sum_Ico_succ_bot h1 (f:=fun u=>((Qe (n+1-m)).1 u:ℚ))
        have h_full:∑ u∈Finset.range (n+2-m),((Qe (n+1-m)).1 u:ℚ) =
         ((Qe (n+1-m)).1 0:ℚ)+∑ u∈Finset.Ico 1 (n+2-m),((Qe (n+1-m)).1 u:ℚ):=by
         rw [←Nat.Ico_zero_eq_range (a:=n+2-m)]
         simpa using Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+2-m)
          (f:=fun u=>((Qe (n+1-m)).1 u:ℚ))
        have h1lt:1< n+2-m:=by omega
        rw [h_full,h01_m h1lt]; ring
       simp only [show s+1-s=1 by omega,show s+2-(s+1)=1 by omega,
        show s+1-(s+1)=0 by omega,show s+1+1-s=2 by omega,
        one_ne_zero,↓reduceIte]
       rw [h_mid_zero,← h_mid]
       linear_combination h_tail_eq
private lemma Qqa :
 (uS - 1)*Qbb^2+(1+(xS-1)*uS)*Qbb +
   xS*uS*((1-Qbw (Qbf Qbb))*uS-1)=0:=by
 have h1:Qcq*(1-Qbb)=1:=by
  calc Qcq*(1-Qbb)=Qcq-Qcq*Qbb:=by ring
   _=(1+Qcq*Qbb)-Qcq*Qbb:=by rw [←Qon]
   _=1:=by ring
 have hmul:=congrArg (·*(1-Qbb)) Qq8
 have hr:xS*uS^2*Qcq*(Qbb-Qbw (Qbf Qbb))*(1-Qbb) =
  xS*uS^2*(Qcq*(1-Qbb))*(Qbb-Qbw (Qbf Qbb)):=by ring
 rw [hr,h1,mul_one] at hmul
 linear_combination -hmul
private lemma Qmw:Qbb=Qbv:=by
 have hcoeff : ∀ n:ℕ,PowerSeries.coeff n Qbb=PowerSeries.coeff n Qbv:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff,Qes,Qj6]
    · have h_dp:=congrArg (PowerSeries.coeff (n+1)) Qqa
      have h_sol:=congrArg (PowerSeries.coeff (n+1)) Qlf
      have h_ev_n:PowerSeries.coeff n (Qbf Qbb)=PowerSeries.coeff n (Qbf Qbv):=by
       simp only [Qbf,PowerSeries.coeff_map,ih n (by omega)]
      have h_c_dp_sq:PowerSeries.coeff (n+1) ((uS-1)*Qbb^2) =
       (uP-1)*∑ i∈Finset.Ico 1 (n+1),PowerSeries.coeff i Qbb*PowerSeries.coeff (n+1-i) Qbb:=by
       rw [uS, show (1:PowerSeries (Polynomial ℚ))=PowerSeries.C 1 from rfl,← map_sub,
        PowerSeries.coeff_C_mul,pow_two,PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
         PowerSeries.coeff i Qbb*PowerSeries.coeff j Qbb),
        ← Nat.Ico_zero_eq_range,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+2),
        Finset.sum_Ico_succ_top (by omega:1≤ n+1)]
       simp [PowerSeries.coeff_zero_eq_constantCoeff,Qes]
      have h_c_sol_sq:PowerSeries.coeff (n+1) ((uS-1)*Qbv^2) =
       (uP-1)*∑ i∈Finset.Ico 1 (n+1),PowerSeries.coeff i Qbv*PowerSeries.coeff (n+1-i) Qbv:=by
       rw [uS, show (1:PowerSeries (Polynomial ℚ))=PowerSeries.C 1 from rfl,← map_sub,
        PowerSeries.coeff_C_mul,pow_two,PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
         PowerSeries.coeff i Qbv*PowerSeries.coeff j Qbv),
        ← Nat.Ico_zero_eq_range,Finset.sum_eq_sum_Ico_succ_bot (by omega:0< n+2),
        Finset.sum_Ico_succ_top (by omega:1≤ n+1)]
       simp [PowerSeries.coeff_zero_eq_constantCoeff,Qj6]
      have h_sq_eq:PowerSeries.coeff (n+1) ((uS-1)*Qbb^2) =
       PowerSeries.coeff (n+1) ((uS-1)*Qbv^2):=by
       rw [h_c_dp_sq,h_c_sol_sq]
       congr 1
       refine Finset.sum_congr rfl fun i hi=>?_
       rw [Finset.mem_Ico] at hi
       rw [ih i (by omega),ih (n+1-i) (by omega)]
      have h_lin_dp:PowerSeries.coeff (n+1) ((1+(xS-1)*uS)*Qbb) =
       (1-uP)*PowerSeries.coeff (n+1) Qbb+uP*PowerSeries.coeff n Qbb:=by
       have h_exp:(1+(xS-1)*uS)*Qbb=(1-uS)*Qbb+xS*(uS*Qbb):=by ring
       rw [h_exp,map_add,uS,
        show (1:PowerSeries (Polynomial ℚ))=PowerSeries.C 1 from rfl,← map_sub,
        PowerSeries.coeff_C_mul,xS,Qbl,PowerSeries.coeff_C_mul]
      have h_lin_sol:PowerSeries.coeff (n+1) ((1+(xS-1)*uS)*Qbv) =
       (1-uP)*PowerSeries.coeff (n+1) Qbv+uP*PowerSeries.coeff n Qbv:=by
       have h_exp:(1+(xS-1)*uS)*Qbv=(1-uS)*Qbv+xS*(uS*Qbv):=by ring
       rw [h_exp,map_add,uS,
        show (1:PowerSeries (Polynomial ℚ))=PowerSeries.C 1 from rfl,← map_sub,
        PowerSeries.coeff_C_mul,xS,Qbl,PowerSeries.coeff_C_mul]
      have h_tail_eq:PowerSeries.coeff (n+1) (xS*uS*((1-Qbw (Qbf Qbb))*uS-1)) =
       PowerSeries.coeff (n+1) (xS*uS*(Qbw Qcm*uS-1)):=by
       rw [mul_assoc xS,mul_assoc xS,xS,Qbl,Qbl,
        uS,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
        map_sub,map_sub,PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_C,
        map_sub,PowerSeries.coeff_one,Qbw,PowerSeries.coeff_map,
        PowerSeries.coeff_map,h_ev_n]
       have hev_sol:PowerSeries.coeff n (Qbf Qbv)=PowerSeries.coeff n (1-Qcm):=by
        rw [Qj1]
       rw [hev_sol,map_sub,PowerSeries.coeff_one]
       simp [map_sub]
      have h_diff:(1-uP)*(PowerSeries.coeff (n+1) Qbb-PowerSeries.coeff (n+1) Qbv)=0:=by
       have hsub:PowerSeries.coeff (n+1) ((uS-1)*Qbb^2+(1+(xS-1)*uS)*Qbb +
        xS*uS*((1-Qbw (Qbf Qbb))*uS-1)) -
        PowerSeries.coeff (n+1) ((uS-1)*Qbv^2+(1+(xS-1)*uS)*Qbv +
        xS*uS*(Qbw Qcm*uS-1))=0:=by
        rw [h_dp,h_sol,sub_self]
       simp only [map_add] at hsub
       rw [h_sq_eq,h_lin_dp,h_lin_sol,h_tail_eq,ih n (by omega)] at hsub
       linear_combination hsub
      have hne:(1-uP:Polynomial ℚ)≠0:=by
       intro h
       have:=congrArg (Polynomial.eval 0) h
       norm_num [uP] at this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h_diff).resolve_left hne)
 ext n s
 rw [hcoeff n]
private lemma Ql0 :
 (1 - 7*PowerSeries.X-8*PowerSeries.X^2)*PowerSeries.derivative ℚ (Qbf Qcq) +
   (15-12*PowerSeries.X)*Qbf Qcq=16:=by
 set a:=Qbf Qcq
 have ha_mul:a*Qcm=1:=by
  have h1:=congrArg Qbf Qon
  rw [map_add,map_one,map_mul,Qmw,Qj1] at h1
  change a=1+a*(1-Qcm) at h1
  linear_combination h1
 have ha_quad:(1+PowerSeries.X)^3*a^2 -
  (1+20*PowerSeries.X-8*PowerSeries.X^2)*a+16*PowerSeries.X=0:=by
  calc (1 + PowerSeries.X)^3*a^2-(1+20*PowerSeries.X-8*PowerSeries.X^2)*a +
        16*PowerSeries.X
   = (1+PowerSeries.X)^3*a^2-(1+20*PowerSeries.X-8*PowerSeries.X^2)*(a*Qcm)*a +
       16*PowerSeries.X*(a*Qcm)^2:=by rw [ha_mul]; ring
   _ = (16*PowerSeries.X*Qcm^2-(1+20*PowerSeries.X-8*PowerSeries.X^2)*Qcm +
         (1+PowerSeries.X)^3)*a^2:=by ring
   _=0:=by rw [Qoz,zero_mul]
 set P:PowerSeries ℚ:=1+20*PowerSeries.X-8*PowerSeries.X^2
 set Q:PowerSeries ℚ:=(1+PowerSeries.X)^3
 set Y:PowerSeries ℚ:=2*Q*a-P
 have hY_sq:Y^2=(1-8*PowerSeries.X)^3:=by
  calc Y^2=4*Q*(Q*a^2-P*a+16*PowerSeries.X)+(P^2-64*PowerSeries.X*Q):=by
        dsimp only [Y]; ring
   _=P^2-64*PowerSeries.X*Q:=by rw [ha_quad,mul_zero,zero_add]
   _=(1-8*PowerSeries.X)^3:=by dsimp only [P,Q]; ring
 have hY_deriv:(1-8*PowerSeries.X)*PowerSeries.derivative ℚ Y=-12*Y:=by
  have hd:=congrArg (PowerSeries.derivative ℚ) hY_sq
  have h_lhs:PowerSeries.derivative ℚ (Y^2)=2*Y*PowerSeries.derivative ℚ Y:=by
   rw [pow_two,Qdt]; ring
  have h_rhs:PowerSeries.derivative ℚ ((1-8*PowerSeries.X)^3) =
   -24*(1-8*PowerSeries.X)^2:=by
   rw [PowerSeries.derivative_pow,map_sub,PowerSeries.derivative_one,zero_sub,
    (map_ofNat PowerSeries.C 8).symm,
    Qdt,PowerSeries.derivative_C,mul_zero,add_zero,PowerSeries.derivative_X,mul_one,
    map_ofNat PowerSeries.C 8]
   push_cast; ring
  rw [h_lhs,h_rhs] at hd
  have hdY:=congrArg (·*Y) hd
  have h_re:2*Y*PowerSeries.derivative ℚ Y*Y=2*Y^2*PowerSeries.derivative ℚ Y:=by ring
  rw [h_re,hY_sq] at hdY
  have hmul0:2*(1-8*PowerSeries.X)^2 *
   ((1-8*PowerSeries.X)*PowerSeries.derivative ℚ Y+12*Y)=0:=by
   linear_combination hdY
  have hc:PowerSeries.constantCoeff (2*(1-8*PowerSeries.X)^2:PowerSeries ℚ)≠0:=by
   simp only [map_mul,map_pow,map_sub,map_one,map_ofNat,PowerSeries.constantCoeff_X]
   norm_num
  have hadd0:=Qbk hc hmul0
  linear_combination hadd0
 have h_dQ:PowerSeries.derivative ℚ Q=3*(1+PowerSeries.X)^2:=by
  dsimp only [Q]
  rw [PowerSeries.derivative_pow,map_add,PowerSeries.derivative_one,zero_add,
   PowerSeries.derivative_X,mul_one]
  push_cast; ring
 have h_dP:PowerSeries.derivative ℚ P=20-16*PowerSeries.X:=by
  dsimp only [P]
  rw [map_sub,map_add,PowerSeries.derivative_one,zero_add,
   (map_ofNat PowerSeries.C 20).symm,
   Qdt,PowerSeries.derivative_C,mul_zero,add_zero,PowerSeries.derivative_X,mul_one,
   map_ofNat PowerSeries.C 20,(map_ofNat PowerSeries.C 8).symm,
   Qdt,PowerSeries.derivative_C,mul_zero,add_zero,PowerSeries.derivative_pow,
   PowerSeries.derivative_X,mul_one,map_ofNat PowerSeries.C 8]
  push_cast; ring
 have h_dY:PowerSeries.derivative ℚ Y =
  2*Q*PowerSeries.derivative ℚ a+6*(1+PowerSeries.X)^2*a-(20-16*PowerSeries.X):=by
  dsimp only [Y]
  rw [map_sub, show (2:PowerSeries ℚ)*Q*a=PowerSeries.C 2*(Q*a) from by
      rw [mul_assoc,(map_ofNat PowerSeries.C 2).symm],
   Qdt,PowerSeries.derivative_C,mul_zero,add_zero,Qdt,h_dQ,h_dP,
   map_ofNat PowerSeries.C 2]
  ring
 rw [h_dY] at hY_deriv
 have h_fac:2*(1+PowerSeries.X)^2 *
  ((1 - 7*PowerSeries.X-8*PowerSeries.X^2)*PowerSeries.derivative ℚ a +
    (15-12*PowerSeries.X)*a-16)=0:=by
  dsimp only [Y,P,Q] at hY_deriv
  linear_combination hY_deriv
 have hc2:PowerSeries.constantCoeff (2*(1+PowerSeries.X)^2:PowerSeries ℚ)≠0:=by
  simp only [map_mul,map_pow,map_add,map_one,map_ofNat,PowerSeries.constantCoeff_X]
  norm_num
 exact sub_eq_zero.mp (Qbk hc2 h_fac)
end AlgebraicPart
end A022558H1Proof
theorem Qof:OMA.R_oeis_a022558_R1.H1:=by
 intro k
 set a:=A022558H1Proof.Qbf A022558H1Proof.Qcq
 have hode:=congrArg (PowerSeries.coeff (k+3)) A022558H1Proof.Ql0
 have h_lhs:PowerSeries.coeff (k+3)
  ((1 - 7*PowerSeries.X-8*PowerSeries.X^2)*PowerSeries.derivative ℚ a +
    (15-12*PowerSeries.X)*a) =
  ((k:ℚ)+4)*PowerSeries.coeff (k+4) a -
    (7*(k:ℚ)+6)*PowerSeries.coeff (k+3) a -
    (8*(k:ℚ)+28)*PowerSeries.coeff (k+2) a:=by
  rw [map_add,sub_mul,sub_mul,one_mul,map_sub,map_sub,sub_mul,map_sub]
  rw [show (7:PowerSeries ℚ)*PowerSeries.X*PowerSeries.derivative ℚ a =
   PowerSeries.C 7*(PowerSeries.X*PowerSeries.derivative ℚ a) from by
    rw [mul_assoc,(map_ofNat PowerSeries.C 7).symm]]
  rw [show (8:PowerSeries ℚ)*PowerSeries.X^2*PowerSeries.derivative ℚ a =
   PowerSeries.C 8*(PowerSeries.X*(PowerSeries.X*PowerSeries.derivative ℚ a)) from by
    rw [pow_two,mul_assoc,mul_assoc,(map_ofNat PowerSeries.C 8).symm]]
  rw [show (15:PowerSeries ℚ)*a=PowerSeries.C 15*a from by
   rw [(map_ofNat PowerSeries.C 15).symm]]
  rw [show (12:PowerSeries ℚ)*PowerSeries.X*a=PowerSeries.C 12*(PowerSeries.X*a) from by
   rw [mul_assoc,(map_ofNat PowerSeries.C 12).symm]]
  simp only [PowerSeries.coeff_C_mul,A022558H1Proof.Qbl,PowerSeries.coeff_derivative]
  push_cast
  ring
 have h_rhs:PowerSeries.coeff (k+3) (16:PowerSeries ℚ)=0:=by
  rw [show (16:PowerSeries ℚ)=PowerSeries.C 16 from rfl,PowerSeries.coeff_C,if_neg (by omega)]
 rw [h_lhs,h_rhs] at hode
 have h_eq_q:((k+4:ℕ):ℚ)*PowerSeries.coeff (k+4) a =
  ((7*k+6:ℕ):ℚ)*PowerSeries.coeff (k+3) a +
  ((8*k+28:ℕ):ℚ)*PowerSeries.coeff (k+2) a:=by
  push_cast
  linear_combination hode
 rw [A022558H1Proof.Qe6,A022558H1Proof.Qe6,
  A022558H1Proof.Qe6] at h_eq_q
 exact_mod_cast h_eq_q
end
section
namespace OMA.R_oeis_a022558_R1_H2_R1
def H1 : Prop :=
 ∀ (h : ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ),
   (∀ n w:ℕ,h n w=(Nat.card {p:Equiv.Perm (Fin n) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        w≤ n∧∀ i j:Fin (n),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ l m w:ℕ,u l m w=(Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
        (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
        (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
        w≤ l+1+m∧∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ n w:ℕ,h (n+1) w=(if w=n+1 then 1 else h n w) +
     ∑ k∈Finset.range n,∑ l∈Finset.range (k+1),(h k l-h k (l+1)) *
       ∑ j∈Finset.range (l+1),u (l-j) (n-k) (w-j))
def H2 : Prop :=
 ∀ (h : ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ),
   (∀ n w:ℕ,h n w=(Nat.card {p:Equiv.Perm (Fin n) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        w≤ n∧∀ i j:Fin (n),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ l m w:ℕ,u l m w=(Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
        (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
        (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
        w≤ l+1+m∧∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ m w:ℕ,1≤ m→ u 0 m w=h m w∧u 1 m w=h (m+1) w-h m (w-1))
def H3 : Prop :=
 ∀ (h : ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ),
   (∀ n w:ℕ,h n w=(Nat.card {p:Equiv.Perm (Fin n) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        w≤ n∧∀ i j:Fin (n),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ l m w:ℕ,u l m w=(Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
        (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
        (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
        w≤ l+1+m∧∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ l m w:ℕ,
     ∑ j∈Finset.range m,h (j+1) 0*(u (l+1) (m-j) w-u 1 (m-j) w) =
       ∑ j∈Finset.range m,(h (j+2) 0-h (j+1) 0)*(u l (m-j) w-u 0 (m-j) w))
def H4 : Prop :=
 ∀ (h : ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ),
   h 0 0=1→ (∀ n w:ℕ,n< w→ h n w=0) →
   (∀ n w:ℕ,h (n+1) w=(if w=n+1 then 1 else h n w) +
     ∑ k∈Finset.range n,∑ l∈Finset.range (k+1),(h k l-h k (l+1)) *
       ∑ j∈Finset.range (l+1),u (l-j) (n-k) (w-j)) →
   (∀ m w:ℕ,1≤ m→ u 0 m w=h m w∧u 1 m w=h (m+1) w-h m (w-1)) →
   (∀ l m w:ℕ,
     ∑ j∈Finset.range m,h (j+1) 0*(u (l+1) (m-j) w-u 1 (m-j) w) =
       ∑ j∈Finset.range m,(h (j+2) 0-h (j+1) 0)*(u l (m-j) w-u 0 (m-j) w)) →
   ∀ k:ℕ,((k:ℤ)+4)*h (k+4) 0=(7*k+6)*h (k+3) 0+(8*k+28)*h (k+2) 0
theorem main:H1→ H2→ H3→ H4→ OMA.R_oeis_a022558_R1.H2:=by
 intro h1 h2 h3 h4 k
 obtain ⟨h, hh⟩:∃ h:ℕ→ ℕ→ ℤ,(∀ n w:ℕ,h n w=(Nat.card {p:Equiv.Perm (Fin n) //
  OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
   OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
   w≤ n∧∀ i j:Fin (n),i< j→ j.val< w→ p i< p j}:ℤ)):=⟨_,fun _ _=>rfl⟩
 obtain ⟨u, hu⟩:∃ u:ℕ→ ℕ→ ℕ→ ℤ,(∀ l m w:ℕ,u l m w=(Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
  OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
   OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
   (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
   (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
   (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
   w≤ l+1+m∧∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j}:ℤ)):=⟨_,fun _ _ _=>rfl⟩
 have key:∀ n:ℕ,h n 0=(Nat.card {p:Equiv.Perm (Fin n) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3]}:ℤ):=by
  intro n
  rw [hh n 0]
  refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight ?_))
  intro p
  constructor
  · rintro ⟨a,b,_⟩
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨a,b,Nat.zero_le _,fun i j _ hj=>absurd hj (Nat.not_lt_zero _)⟩
 have h00:h 0 0=1:=by
  rw [key 0]
  have hall:∀ p:Equiv.Perm (Fin 0),OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3]:=by
   intro p
   constructor<;> · rintro ⟨f,_⟩; exact (f 0).elim0
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  simp
 have hbig:∀ n w:ℕ,n< w→ h n w=0:=by
  intro n w hnw
  rw [hh n w]
  have : IsEmpty {p:Equiv.Perm (Fin n) //
   OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
    OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
    w≤ n∧∀ i j:Fin (n),i< j→ j.val< w→ p i< p j} :=
   ⟨fun p=>absurd p.2.2.2.1 (by omega)⟩
  simp
 have hk:=h4 h u h00 hbig (h1 h u hh hu) (h2 h u hh hu) (h3 h u hh hu) k
 rw [key,key,key] at hk
 exact_mod_cast hk
end OMA.R_oeis_a022558_R1_H2_R1
end
section
namespace A022558LastValue
open OMA.S_oeis_a022558
open scoped BigOperators
private structure Word (n:ℕ) where
 val:ℕ→ ℕ
 bound:∀ i,i< n→ val i< n
 inj:∀ {i j},i< n→ j< n→ val i=val j→ i=j
 outside:∀ i,n≤ i→ val i=0
private instance {n:ℕ}:CoeFun (Word n) (fun _=>ℕ→ ℕ):=⟨Word.val⟩
private theorem Word.ext {n:ℕ} {p q:Word n} (h:∀ i,i< n→ p i=q i):p=q:=by
 have he:p.val=q.val:=funext fun i=>by
  by_cases hi:i< n
  · exact h i hi
  · rw [p.outside i (by omega),q.outside i (by omega)]
 cases p
 cases q
 cases he
 rfl
private def Word.Qe0 {n:ℕ} (p:Equiv.Perm (Fin n)):Word n where
 val i:=if hi:i< n then (p ⟨i,hi⟩).val else 0
 bound i hi:=by simp [hi]
 inj:=by
  intro i j hi hj h
  simp only [dif_pos hi,dif_pos hj] at h
  exact congrArg Fin.val (p.injective (Fin.ext h))
 outside i hi:=dif_neg (by omega)
private theorem Word.Qv {n:ℕ} (p:Equiv.Perm (Fin n)) (i:Fin n) :
 Word.Qe0 p i.val=(p i).val:=dif_pos i.isLt
private noncomputable def Word.toPerm {n:ℕ} (p:Word n):Equiv.Perm (Fin n) :=
 Equiv.ofBijective (fun i=>⟨p i.val,p.bound _ i.isLt⟩)
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h=>Fin.ext (p.inj i.isLt j.isLt (congrArg Fin.val h)),rfl⟩)
private theorem Word.Qgu {n:ℕ} (p:Word n) (i:Fin n) :
 (p.toPerm i).val=p i.val:=rfl
private noncomputable def Word.equiv (n:ℕ):Equiv.Perm (Fin n) ≃ Word n where
 toFun:=Word.Qe0
 invFun:=Word.toPerm
 left_inv p:=Equiv.ext fun i=>Fin.ext (Word.Qv p i)
 right_inv p:=Word.ext fun i hi=>Word.Qv p.toPerm ⟨i,hi⟩
private instance (n:ℕ):Finite (Word n):=Finite.of_equiv _ (Word.equiv n)
private theorem Word.surj {n:ℕ} (p:Word n) (v:ℕ) (hv:v< n) :
 ∃ i,i< n∧p i=v:=by
 obtain ⟨i,hi⟩:=p.toPerm.surjective ⟨v,hv⟩
 exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩
private def Inc {n:ℕ} (p:Word n) (w:ℕ):Prop :=
 ∀ i j:ℕ,i< j→ j< w→ p i< p j
private def Q9 {n:ℕ} (p:Word n) (w:ℕ):Prop:=w≤ n∧Inc p w
private theorem Q9.mono {n:ℕ} {p:Word n} {a b:ℕ} (h:Q9 p b) (hab:a≤ b) :
 Q9 p a:=⟨hab.trans h.1,fun i j hij hj=>h.2 i j hij (by omega)⟩
private def Qpc {n:ℕ} (p:Word n):Prop :=
 ∃ a b c d:ℕ,a< b∧b< c∧c< d∧d< n ∧
   p b< p a∧p a< p d∧p d< p c
private def Qqx {n:ℕ} (p:Word n):Prop :=
 ∃ a b c d e f:ℕ,a< b∧b< c∧c< d∧d< e∧e< f∧f< n ∧
   p b< p d∧p d< p f∧p f< p a∧p a< p c∧p c< p e
private def Qc5 {n:ℕ} (p:Word n):Prop:=¬ Qpc p∧¬ Qqx p
private theorem Qj5 {n:ℕ} (p:Equiv.Perm (Fin n)) :
 AvoidsPattern p ![2,1,4,3]↔¬ Qpc (Word.Qe0 p):=by
 apply not_congr
 constructor
 · rintro ⟨f,hf⟩
   refine ⟨(f 0).val,(f 1).val,(f 2).val,(f 3).val,?_,?_,?_,(f 3).isLt,?_,?_,?_⟩
   · exact f.strictMono (by decide:(0:Fin 4)< 1)
   · exact f.strictMono (by decide:(1:Fin 4)< 2)
   · exact f.strictMono (by decide:(2:Fin 4)< 3)
   all_goals simp only [Word.Qv]
   · exact (hf 1 0).mpr (by decide)
   · exact (hf 0 3).mpr (by decide)
   · exact (hf 3 2).mpr (by decide)
 · rintro ⟨a,b,c,d,hab,hbc,hcd,hd,hba,had,hdc⟩
   let va:Fin n:=⟨a,by omega⟩
   let vb:Fin n:=⟨b,by omega⟩
   let vc:Fin n:=⟨c,by omega⟩
   let vd:Fin n:=⟨d,hd⟩
   let f:Fin 4→ Fin n:=![va,vb,vc,vd]
   have hm:StrictMono f:=by
    intro i j hij
    fin_cases i<;> fin_cases j<;> simp [f,va,vb,vc,vd,Fin.lt_def] at hij ⊢<;> omega
   have hba':(p vb).val< (p va).val:=by simpa only [←Word.Qv] using hba
   have had':(p va).val< (p vd).val:=by simpa only [←Word.Qv] using had
   have hdc':(p vd).val< (p vc).val:=by simpa only [←Word.Qv] using hdc
   refine ⟨OrderEmbedding.ofStrictMono f hm,fun i j=>?_⟩
   clear hba had hdc
   fin_cases i<;> fin_cases j <;>
    simp [f,Fin.lt_def,OrderEmbedding.ofStrictMono,-Fin.val_fin_lt]<;> omega
private theorem Qj4 {n:ℕ} (p:Equiv.Perm (Fin n)) :
 AvoidsPattern p ![4,1,5,2,6,3]↔¬ Qqx (Word.Qe0 p):=by
 apply not_congr
 constructor
 · rintro ⟨f,hf⟩
   refine ⟨(f 0).val,(f 1).val,(f 2).val,(f 3).val,(f 4).val,(f 5).val,
    ?_,?_,?_,?_,?_,(f 5).isLt,?_,?_,?_,?_,?_⟩
   · exact f.strictMono (by decide:(0:Fin 6)< 1)
   · exact f.strictMono (by decide:(1:Fin 6)< 2)
   · exact f.strictMono (by decide:(2:Fin 6)< 3)
   · exact f.strictMono (by decide:(3:Fin 6)< 4)
   · exact f.strictMono (by decide:(4:Fin 6)< 5)
   all_goals simp only [Word.Qv]
   · exact (hf 1 3).mpr (by decide)
   · exact (hf 3 5).mpr (by decide)
   · exact (hf 5 0).mpr (by decide)
   · exact (hf 0 2).mpr (by decide)
   · exact (hf 2 4).mpr (by decide)
 · rintro ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,hf,hbd,hdf,hfa,hac,hce⟩
   let va:Fin n:=⟨a,by omega⟩
   let vb:Fin n:=⟨b,by omega⟩
   let vc:Fin n:=⟨c,by omega⟩
   let vd:Fin n:=⟨d,by omega⟩
   let ve:Fin n:=⟨e,by omega⟩
   let vf:Fin n:=⟨f,hf⟩
   let g:Fin 6→ Fin n:=![va,vb,vc,vd,ve,vf]
   have hm:StrictMono g:=by
    intro i j hij
    fin_cases i<;> fin_cases j<;> simp [g,va,vb,vc,vd,ve,vf,Fin.lt_def] at hij ⊢<;> omega
   have hbd':(p vb).val< (p vd).val:=by simpa only [←Word.Qv] using hbd
   have hdf':(p vd).val< (p vf).val:=by simpa only [←Word.Qv] using hdf
   have hfa':(p vf).val< (p va).val:=by simpa only [←Word.Qv] using hfa
   have hac':(p va).val< (p vc).val:=by simpa only [←Word.Qv] using hac
   have hce':(p vc).val< (p ve).val:=by simpa only [←Word.Qv] using hce
   refine ⟨OrderEmbedding.ofStrictMono g hm,fun i j=>?_⟩
   clear hbd hdf hfa hac hce
   fin_cases i<;> fin_cases j <;>
    simp [g,Fin.lt_def,OrderEmbedding.ofStrictMono,-Fin.val_fin_lt]<;> omega
private theorem prefix_iff {n w:ℕ} (p:Equiv.Perm (Fin n)) :
 Q9 (Word.Qe0 p) w ↔
  w≤ n∧∀ i j:Fin n,i< j→ j.val< w→ p i< p j:=by
 constructor
 · rintro ⟨hw,hp⟩
   exact ⟨hw,fun i j hij hj=>by simpa only [Fin.lt_def,Word.Qv] using hp _ _ hij hj⟩
 · rintro ⟨hw,hp⟩
   refine ⟨hw,fun i j hij hj=>?_⟩
   simpa only [Fin.lt_def,← Word.Qv] using
    hp ⟨i,by omega⟩ ⟨j,by omega⟩ hij hj
private abbrev H (n w:ℕ):={p:Word n // Qc5 p∧Q9 p w}
private def LowInc {n:ℕ} (p:Word n) (k:ℕ):Prop :=
 ∀ i j:ℕ,i< j→ j< n→ p i< k→ p j< k→ p i< p j
private abbrev Core (l m w:ℕ) :=
 {p:Word (l+1+m) // Qc5 p∧p (l+m)=l∧LowInc p l∧Q9 p w}
private abbrev U (l m w:ℕ) :=
 {p:Word (l+1+m) //
   Qc5 p∧p (l+m)=l∧LowInc p l∧(0< l→ p 0≠0)∧Q9 p w}
private abbrev Exact (k l:ℕ) :=
 {p:Word k // Qc5 p∧Q9 p l∧¬ Q9 p (l+1)}
private theorem Qrl (n w:ℕ) :
 Nat.card (H n w)=Nat.card {p:Equiv.Perm (Fin n) //
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
  w≤ n∧∀ i j:Fin n,i< j→ j.val< w→ p i< p j}:=by
 symm
 apply Nat.card_congr
 apply Equiv.subtypeEquiv (Word.equiv n)
 intro p
 exact ((Qj5 p).and ((Qj4 p).and (prefix_iff p).symm)).trans and_assoc.symm
private theorem Qrk (l m w:ℕ) :
 Nat.card (U l m w)=Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
  (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
  (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
  (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
  w≤ l+1+m∧∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j}:=by
 symm
 apply Nat.card_congr
 apply Equiv.subtypeEquiv (Word.equiv _)
 intro p
 symm
 change (Qc5 (Word.Qe0 p)∧Word.Qe0 p (l+m)=l ∧
  LowInc (Word.Qe0 p) l∧(0< l→ Word.Qe0 p 0≠0) ∧
  Q9 (Word.Qe0 p) w)↔_
 rw [Qc5,and_assoc,← Qj5,← Qj4,prefix_iff]
 apply Iff.and Iff.rfl
 apply Iff.and Iff.rfl
 refine Iff.and ?_ (Iff.and ?_ (Iff.and ?_ Iff.rfl))
 · constructor
   · intro h i hi
     rw [←Word.Qv,hi]
     exact h
   · intro h
     simpa only [←Word.Qv] using h ⟨l+m,by omega⟩ rfl
 · constructor
   · intro h i j hij hi hj
     simpa only [Fin.lt_def,Word.Qv] using h i.val j.val hij j.isLt
      (by simpa only [Word.Qv]) (by simpa only [Word.Qv])
   · intro h i j hij hj hi hj'
     let a:Fin (l+1+m):=⟨i,by omega⟩
     let b:Fin (l+1+m):=⟨j,hj⟩
     simpa only [Fin.lt_def,← Word.Qv] using
      h a b hij (by simpa only [←Word.Qv]) (by simpa only [←Word.Qv])
 · constructor
   · intro h hl i hi
     rw [←Word.Qv,hi]
     exact h hl
   · intro h hl
     simpa only [←Word.Qv] using h hl ⟨0,by omega⟩ rfl
private theorem Qei {a b:ℕ} {p:Word a} {q:Word b} (hq:Qc5 q)
 (f:ℕ→ ℕ) (hf:∀ i j,i< j→ j< a→ f i< f j) (hb:∀ i,i< a→ f i< b)
 (hv:∀ i j,i< a→ j< a→ (p i< p j↔q (f i)< q (f j))):Qc5 p:=by
 constructor
 · rintro ⟨i,j,k,t,hij,hjk,hkt,ht,hji,hit,htk⟩
   exact hq.1 ⟨f i,f j,f k,f t,hf i j hij (by omega),hf j k hjk (by omega),hf k t hkt (by omega),hb t ht,
    (hv j i (by omega) (by omega)).mp hji,(hv i t (by omega) ht).mp hit,
    (hv t k ht (by omega)).mp htk⟩
 · rintro ⟨i,j,k,t,u,v,hij,hjk,hkt,htu,huv,hv',hjt,htv,hvi,hik,hku⟩
   exact hq.2 ⟨f i,f j,f k,f t,f u,f v,hf i j hij (by omega),hf j k hjk (by omega),hf k t hkt (by omega),hf t u htu (by omega),hf u v huv (hv'),
    hb v hv',(hv j t (by omega) (by omega)).mp hjt,(hv t v (by omega) hv').mp htv,
    (hv v i hv' (by omega)).mp hvi,(hv i k (by omega) (by omega)).mp hik,
    (hv k u (by omega) (by omega)).mp hku⟩
private def Word.ofFun {n:ℕ} (f:ℕ→ ℕ)
 (hb:∀ i,i< n→ f i< n)
 (hi:∀ i j,i< n→ j< n→ f i=f j→ i=j):Word n where
 val i:=if i< n then f i else 0
 bound i h:=by simpa only [if_pos h] using hb i h
 inj:=by
  intro i j h₁ h₂ h
  exact hi i j h₁ h₂ (by simpa only [if_pos h₁,if_pos h₂] using h)
 outside i h:=if_neg (by omega)
private theorem Word.Qb6 {n:ℕ} {f:ℕ→ ℕ} {hb hi} {i:ℕ} (h:i< n) :
 Word.ofFun (n:=n) f hb hi i=f i:=if_pos h
private def Qg2 {n:ℕ} (p:Word n) (k:ℕ):Finset (Fin n) :=
 Finset.univ.filter fun i=>p i.val< k
@[simp] private theorem Qff {n k:ℕ} {p:Word n} {i:Fin n} :
   i∈Qg2 p k↔p i.val< k:=by simp [Qg2]
private noncomputable def Qnz {n k:ℕ} (p:Word n) (hk:k≤ n) :
 {i:Fin n // i∈Qg2 p k} ≃ Fin k where
 toFun i:=⟨p i.val.val,Qff.mp i.property⟩
 invFun v:=⟨p.toPerm.symm ⟨v.val,by omega⟩,Qff.mpr (by
  rw [←Word.Qgu,Equiv.apply_symm_apply]
  exact v.isLt)⟩
 left_inv i:=by
  apply Subtype.ext
  apply p.toPerm.injective
  simp only [Equiv.apply_symm_apply]
  rfl
 right_inv v:=by
  apply Fin.ext
  change p (p.toPerm.symm ⟨v.val,by omega⟩).val=v.val
  rw [←Word.Qgu,Equiv.apply_symm_apply]
private theorem Qjz {n k:ℕ} (p:Word n) (hk:k≤ n) :
 (Qg2 p k).card=k:=by
 rw [←Fintype.card_coe]
 exact (Fintype.card_congr (Qnz p hk)).trans (Fintype.card_fin k)
private noncomputable def Qkx {n k:ℕ} (p:Word n) (hk:k≤ n) :
 Fin k ↪o Fin n:=(Qg2 p k).orderEmbOfFin (Qjz p hk)
private noncomputable def Q8 {n k:ℕ} (p:Word n) (hk:k≤ n) (s:ℕ):ℕ :=
 if hs:s< k then (Qkx p hk ⟨s,hs⟩).val else 0
private theorem Qdw {n k:ℕ} {p:Word n} {hk:k≤ n} {s:ℕ} (hs:s< k) :
 Q8 p hk s=(Qkx p hk ⟨s,hs⟩).val:=dif_pos hs
private theorem Qdv {n k:ℕ} {p:Word n} {hk:k≤ n} {s:ℕ} (hs:s< k) :
 Q8 p hk s< n:=by rw [Qdw hs]; exact Fin.isLt _
private theorem Qgn {n k:ℕ} {p:Word n} {hk:k≤ n} {s:ℕ} (hs:s< k) :
 p (Q8 p hk s)< k:=by
 rw [Qdw hs]
 exact Qff.mp (Finset.orderEmbOfFin_mem _ _ _)
private theorem Q3 {n k:ℕ} {p:Word n} {hk:k≤ n} {s t:ℕ}
 (hs:s< k) (ht:t< k):Q8 p hk s< Q8 p hk t↔s< t:=by
 rw [Qdw hs,Qdw ht]
 exact (Qkx p hk).lt_iff_lt
private theorem Qb1 {n k:ℕ} {p:Word n} (hk:k≤ n)
 {i:ℕ} (hi:i< n) (hv:p i< k):∃ s,s< k∧Q8 p hk s=i:=by
 have hm:(⟨i,hi⟩:Fin n)∈Qg2 p k:=Qff.mpr hv
 obtain ⟨s,hs⟩:=((Qg2 p k).orderIsoOfFin (Qjz p hk)).surjective ⟨⟨i,hi⟩,hm⟩
 exact ⟨s.val,s.isLt,(Qdw s.isLt).trans (congrArg (fun x=>x.val.val) hs)⟩
private noncomputable def low {n k:ℕ} (p:Word n) (hk:k≤ n):Word k :=
 Word.ofFun (fun s=>p (Q8 p hk s)) (fun _ hs=>Qgn hs)
  (by
    intro i j hi hj he
    have hh:=p.inj (Qdv hi) (Qdv hj) he
    rcases lt_trichotomy i j with ht | rfl | ht
    · exact absurd hh (ne_of_lt ((Q3 hi hj).mpr ht))
    · rfl
    · exact absurd hh.symm (ne_of_lt ((Q3 hj hi).mpr ht)))
private theorem Qbg {n k:ℕ} {p:Word n} {hk:k≤ n} {s:ℕ} (hs:s< k) :
 low p hk s=p (Q8 p hk s):=Word.Qb6 hs
private theorem Qqq {n k:ℕ} {p:Word n} (hk:k≤ n) (hp:Qc5 p) :
 Qc5 (low p hk) :=
 Qei hp (Q8 p hk) (fun _ _ hij hj=>(Q3 (by omega) hj).mpr hij)
  (fun _=>Qdv) (fun _ _ hi hj=>by rw [Qbg hi,Qbg hj])
private theorem Qhx {n k:ℕ} {p:Word (n+1)} {hk:k≤ n+1}
 (hp:p n=k) {s:ℕ} (hs:s< k):Q8 p hk s< n:=by
 have h₁:Q8 p hk s< n+1:=Qdv hs
 have h₂:p (Q8 p hk s)< k:=Qgn hs
 by_contra! h
 have:Q8 p hk s=n:=by omega
 rw [this,hp] at h₂
 omega
private theorem Qn0 {k m:ℕ} {p:Word (k+m+1)} {hk:k≤ k+m+1}
 (hp:p (k+m)=k) {s:ℕ} (hs:s< k)
 (htail:∀ i,Q8 p hk s≤ i→ i< k+m→ p i< k) :
 Q8 p hk s=m+s:=by
 generalize he:k-s=t
 induction t generalizing s with
 | zero=>omega
 | succ t ih =>
   by_cases hlast:s+1=k
   · have hpos:=Qhx (hk:=hk) hp hs
     have hi:Q8 p hk s≤ k+m-1:=by omega
     obtain ⟨j,hj,hjpos⟩:=Qb1 (p:=p) hk (i:=k+m-1) (by omega)
      (htail _ hi (by omega))
     by_contra! hne
     have hlt:Q8 p hk s< Q8 p hk j:=by omega
     have:=(Q3 (p:=p) (hk:=hk) hs hj).mp hlt
     omega
   · have hs':s+1< k:=by omega
     have hnext:=(Q3 (p:=p) (hk:=hk) hs hs').mpr (by omega)
     have hnextlt:=Qhx (hk:=hk) hp hs'
     have hn:=ih hs' (fun i hi hit=>htail i (by omega) hit) (by omega)
     obtain ⟨j,hj,hjpos⟩:=Qb1 (p:=p) hk (i:=Q8 p hk s+1) (by omega)
      (htail _ (by omega) (by omega))
     have hsj:s< j:=(Q3 (p:=p) (hk:=hk) hs hj).mp (by omega)
     have hstep:Q8 p hk j=Q8 p hk (s+1):=by
      rcases lt_or_ge (s+1) j with h | h
      · have:=(Q3 (p:=p) (hk:=hk) hs' hj).mpr h
        omega
      · have:j=s+1:=by omega
        rw [this]
     omega
private theorem Qiv {k l m:ℕ} {p:Word (k+m+1)}
 {hk:k≤ k+m+1} (h₄:¬ Qpc p) (hp:p (k+m)=k)
 (hl:Q9 (low p hk) l) (hl':¬ Q9 (low p hk) (l+1)) :
 ∀ s,l≤ s→ s< k→ Q8 p hk s=m+s:=by
 have hlk:=hl.1
 by_cases h:l< k
 · have hinv:∃ a,a< l∧p (Q8 p hk l)< p (Q8 p hk a):=by
    by_contra! hno
    apply hl'
    refine ⟨by omega,fun a b hab hb=>?_⟩
    rcases lt_or_ge b l with hb' | hb'
    · exact hl.2 a b hab hb'
    · have hb'':b=l:=by omega
      subst b
      rw [Qbg (by omega),Qbg h]
      have hne:p (Q8 p hk a)≠p (Q8 p hk l):=by
       intro heq
       have hh:=p.inj (Qdv (by omega:a< k)) (Qdv h) heq
       exact (ne_of_lt ((Q3 (by omega:a< k) h).mpr hab)) hh
      have:=hno a hab
      omega
   obtain ⟨a,ha,hainv⟩:=hinv
   have htail:∀ i,Q8 p hk l≤ i→ i< k+m→ p i< k:=by
    intro i hi hin
    by_contra! hhigh
    have hlval:p (Q8 p hk l)< k:=Qgn h
    have hval:p (Q8 p hk a)< k:=Qgn (by omega:a< k)
    have hap:Q8 p hk a< Q8 p hk l:=(Q3 (by omega) h).mpr ha
    have hne:p i≠k:=fun he=>by
     have:=p.inj (by omega:i< k+m+1) (by omega:k+m< k+m+1) (he.trans hp.symm)
     omega
    have hix:Q8 p hk l≠i:=fun he=>by rw [he] at hlval; omega
    apply h₄
    exact ⟨_,_,i,k+m,hap,by omega,hin,by omega,hainv,
     by rw [hp]; omega,by rw [hp]; omega⟩
   intro s hs hs'
   apply Qn0 hp hs'
   intro i hsi hi
   apply htail i _ hi
   rcases lt_or_eq_of_le hs with hs | rfl
   · have:=(Q3 (p:=p) (hk:=hk) h hs').mpr hs
     omega
   · exact hsi
 · intro _ _ _
   omega
private noncomputable def Word.pos {n:ℕ} (p:Word n) (v:ℕ):ℕ :=
 if hv:v< n then (p.toPerm.symm ⟨v,hv⟩).val else 0
private theorem Word.Qgb {n:ℕ} (p:Word n) {v:ℕ} (hv:v< n) :
 p.pos v< n:=by
 rw [Word.pos,dif_pos hv]
 exact Fin.isLt _
private theorem Word.Qfa {n:ℕ} (p:Word n) {v:ℕ} (hv:v< n) :
 p (p.pos v)=v:=by
 rw [Word.pos,dif_pos hv,← Word.Qgu,Equiv.apply_symm_apply]
private theorem Word.Qpm {n:ℕ} (p:Word n) {i:ℕ} (hi:i< n) :
 p.pos (p i)=i:=p.inj (p.Qgb (p.bound i hi)) hi (p.Qfa (p.bound i hi))
private def Q5 {k:ℕ} (q:Word k) (l v:ℕ):ℕ :=
 if v< l then q v else v+(k-l)
private theorem Qek {k l v:ℕ} {q:Word k} (hl:l≤ k) :
 Q5 q l v< k↔v< l:=by
 by_cases hv:v< l
 · simp [Q5,hv,q.bound _ (by omega:v< k)]
 · rw [Q5,if_neg hv]
   omega
private theorem Qcz {k l a b:ℕ} {q:Word k} (hl:Q9 q l) :
 Q5 q l a< Q5 q l b↔a< b:=by
 have h:=hl.1
 by_cases ha:a< l<;> by_cases hb:b< l
 · simp only [Q5,if_pos ha,if_pos hb]
   constructor
   · intro he
     rcases lt_trichotomy a b with hlt | rfl | hgt
     · exact hlt
     · omega
     · have:=hl.2 b a hgt ha
       omega
   · exact fun hab=>hl.2 a b hab hb
 · have:=q.bound a (by omega:a< k)
   simp only [Q5,if_pos ha,if_neg hb]
   omega
 · have:=q.bound b (by omega:b< k)
   simp only [Q5,if_neg ha,if_pos hb]
   omega
 · simp only [Q5,if_neg ha,if_neg hb]
   omega
private theorem Qil {k l a b:ℕ} {q:Word k} (hl:Q9 q l)
 (h:Q5 q l a=Q5 q l b):a=b:=by
 rcases lt_trichotomy a b with hab | hab | hab
 · exact (ne_of_lt ((Qcz hl).mpr hab) h).elim
 · exact hab
 · exact (ne_of_lt ((Qcz hl).mpr hab) h.symm).elim
private def Qb5 (k l m i:ℕ):ℕ:=if i< l+m then i else k+m
private theorem Qc1 {k l m i:ℕ} (hl:l≤ k) (_hi:i< l+1+m) :
 Qb5 k l m i< k+m+1:=by unfold Qb5; split<;> omega
private theorem Qfm {k l m i j:ℕ} (hl:l≤ k) (hij:i< j)
 (hj:j< l+1+m):Qb5 k l m i< Qb5 k l m j:=by
 have hi:i< l+m:=by omega
 unfold Qb5
 rw [if_pos hi]
 split<;> omega
private def Qfs {k l m:ℕ} (p:Word (k+m+1)) (q:Word k)
 (r:Word (l+1+m)):Prop :=
 (∀ i,i< l+m→ p i=Q5 q l (r i)) ∧
 (∀ i,l+m≤ i→ i< k+m→ p i=q (i-m))∧p (k+m)=k
private noncomputable def glue {k l m:ℕ} {q:Word k}
 (hl:Q9 q l) {r:Word (l+1+m)} (hr:r (l+m)=l):Word (k+m+1) :=
 Word.ofFun
  (fun i=>if i< l+m then Q5 q l (r i) else if i< k+m then q (i-m) else k)
  (by
    intro i hi
    split
    · rename_i h
      have hrv:=r.bound i (by omega:i< l+1+m)
      have hlk:=hl.1
      unfold Q5
      split
      · exact Nat.lt_of_lt_of_le (q.bound _ (by omega)) (by omega)
      · omega
    · split
      · exact Nat.lt_of_lt_of_le (q.bound _ (by omega)) (by omega)
      · omega)
  (by
    intro i j hi hj he
    have hlk:=hl.1
    have pivot (t:ℕ) (ht:t< l+m):Q5 q l (r t)≠k:=by
     intro heq
     have hv:¬ r t< l:=by
      intro h
      have:=(Qek (q:=q) hlk).mpr h
      omega
     have hrt:r t=l:=by simp only [Q5,if_neg hv] at heq; omega
     have:=r.inj (by omega:t< l+1+m) (by omega:l+m< l+1+m)
      (hrt.trans hr.symm)
     omega
    have cross (a b:ℕ) (ha:a< l+m) (hb:l+m≤ b) (hb':b< k+m) :
     Q5 q l (r a)≠q (b-m):=by
     intro heq
     have hqv:=q.bound (b-m) (by omega)
     have hrl:r a< l:=(Qek hlk).mp (by rwa [heq])
     rw [Q5,if_pos hrl] at heq
     have:=q.inj (by omega:r a< k) (by omega:b-m< k) heq
     omega
    by_cases hic:i< l+m<;> by_cases hjc:j< l+m
    · simp only [if_pos hic,if_pos hjc] at he
      exact r.inj (by omega) (by omega) (Qil hl he)
    · simp only [if_pos hic,if_neg hjc] at he
      split at he
      · exact (cross i j hic (by omega) (by assumption) he).elim
      · exact (pivot i hic he).elim
    · simp only [if_neg hic,if_pos hjc] at he
      split at he
      · exact (cross j i hjc (by omega) (by assumption) he.symm).elim
      · exact (pivot j hjc he.symm).elim
    · simp only [if_neg hic,if_neg hjc] at he
      by_cases hit:i< k+m<;> by_cases hjt:j< k+m
      · simp only [if_pos hit,if_pos hjt] at he
        have:=q.inj (by omega:i-m< k) (by omega:j-m< k) he
        omega
      · have hb:=q.bound (i-m) (by omega)
        simp only [if_pos hit,if_neg hjt] at he
        omega
      · have hb:=q.bound (j-m) (by omega)
        simp only [if_neg hit,if_pos hjt] at he
        omega
      · omega)
private theorem Qk1 {k l m:ℕ} {q:Word k}
 (hl:Q9 q l) {r:Word (l+1+m)} (hr:r (l+m)=l) :
 Qfs (glue hl hr) q r:=by
 have hlk:=hl.1
 refine ⟨fun i hi=>?_,fun i hi hi'=>?_,?_⟩
 · rw [glue,Word.Qb6 (by omega),if_pos hi]
 · rw [glue,Word.Qb6 (by omega),if_neg (by omega),if_pos hi']
 · rw [glue,Word.Qb6 (by omega),if_neg (by omega),if_neg (by omega)]
private theorem Qfs.values {k l m:ℕ} {p:Word (k+m+1)} {q:Word k}
 {r:Word (l+1+m)} (hg:Qfs p q r) (hl:l≤ k) (hr:r (l+m)=l)
 {i:ℕ} (hi:i< l+1+m):p (Qb5 k l m i)=Q5 q l (r i):=by
 by_cases hic:i< l+m
 · simpa only [Qb5,if_pos hic] using hg.1 i hic
 · have he:i=l+m:=by omega
   subst i
   rw [Qb5,if_neg (by omega),hg.2.2,hr,Q5,if_neg (by omega)]
   omega
private theorem Qpw {k l m:ℕ} {p:Word (k+m+1)} {q:Word k}
 {r:Word (l+1+m)} (hg:Qfs p q r) (hl:Q9 q l) (hr:r (l+m)=l)
 (hp:Qc5 p):Qc5 r :=
 Qei hp (Qb5 k l m) (fun _ _=>Qfm hl.1)
  (fun _=>Qc1 hl.1)
  (fun _ _ hi hj=>by rw [hg.values hl.1 hr hi,hg.values hl.1 hr hj,Qcz hl])
private theorem Qi0 {k l m w:ℕ} {p:Word (k+m+1)} {q:Word k}
 {r:Word (l+1+m)} (hg:Qfs p q r) (hl:Q9 q l) (hr:r (l+m)=l)
 (hm:0< m):Q9 p w↔Q9 r w:=by
 have hlk:=hl.1
 by_cases hw:w≤ l+m
 · have hinc (i j:ℕ) (hij:i< j) (hj:j< w):p i< p j↔r i< r j:=by
    rw [hg.1 i (by omega),hg.1 j (by omega),Qcz hl]
   exact ⟨fun hp=>⟨by omega,fun i j hij hj=>(hinc i j hij hj).mp (hp.2 i j hij hj)⟩,
    fun hp=>⟨by omega,fun i j hij hj=>(hinc i j hij hj).mpr (hp.2 i j hij hj)⟩⟩
 · obtain ⟨i,hi,hiv⟩:=r.surj (l+1) (by omega)
   have hne:i≠l+m:=by
    intro he
    rw [he,hr] at hiv
    omega
   have hic:i< l+m:=by omega
   have hpi:p i=k+1:=by
    rw [hg.1 i hic,hiv,Q5,if_neg (by omega)]
    omega
   have hpc:p (l+m)≤ k:=by
    rcases lt_or_eq_of_le hlk with h | h
    · rw [hg.2.1 (l+m) le_rfl (by omega)]
      have:=q.bound (l+m-m) (by omega)
      omega
    · rw [h,hg.2.2]
   exact ⟨fun hp=>by have:=hp.2 i (l+m) hic (by omega); omega,
    fun hp=>by have:=hp.2 i (l+m) hic (by omega); omega⟩
private theorem Qi5 {k l m:ℕ} {p:Word (k+m+1)} {q:Word k}
 {r:Word (l+1+m)} (hg:Qfs p q r) (hl:l≤ k) (hr:r (l+m)=l)
 (hinc:LowInc r l) (hk:k≤ k+m+1):low p hk=q:=by
 have hc (s:ℕ) (hs:s< l):r.pos s< l+m:=by
  have hb:=r.Qgb (by omega:s< l+1+m)
  have hv:=r.Qfa (by omega:s< l+1+m)
  have hne:r.pos s≠l+m:=fun he=>by rw [he,hr] at hv; omega
  omega
 let f:Fin k→ Fin (k+m+1):=fun s =>
  if hs:s.val< l then ⟨r.pos s.val,by have:=hc s.val hs; omega⟩
  else ⟨m+s.val,by omega⟩
 have hfvalue (s:Fin k):p (f s).val=q s.val:=by
  by_cases hs:s.val< l
  · simp only [f,dif_pos hs]
    rw [hg.1 _ (hc _ hs),r.Qfa (by omega),Q5,if_pos hs]
  · simp only [f,dif_neg hs]
    rw [hg.2.1 _ (by omega) (by omega),Nat.add_sub_cancel_left]
 have hmono:StrictMono f:=by
  intro s t hst
  have hst':s.val< t.val:=hst
  by_cases hs:s.val< l<;> by_cases ht:t.val< l
  · simp only [f,dif_pos hs,dif_pos ht,Fin.lt_def]
    have hvs:=r.Qfa (by omega:s.val< l+1+m)
    have hvt:=r.Qfa (by omega:t.val< l+1+m)
    rcases lt_trichotomy (r.pos s.val) (r.pos t.val) with h | h | h
    · exact h
    · rw [h] at hvs
      omega
    · have:=hinc _ _ h (by have:=hc _ hs; omega) (by rwa [hvt]) (by rwa [hvs])
      omega
  · simp only [f,dif_pos hs,dif_neg ht,Fin.lt_def]
    have:=hc s.val hs
    omega
  · omega
  · simp only [f,dif_neg hs,dif_neg ht,Fin.lt_def]
    omega
 have he:f=Qkx p hk :=
  Finset.orderEmbOfFin_unique _ (fun s=>Qff.mpr (by rw [hfvalue]; exact q.bound _ s.isLt)) hmono
 apply Word.ext
 intro s hs
 rw [Qbg hs,Qdw hs,← he]
 exact hfvalue ⟨s,hs⟩
private theorem Qg1 {n k:ℕ} {p:Word n} (hk:k≤ n)
 {i:ℕ} (hi:i< n) (hv:p i< k) :
 Q8 p hk ((low p hk).pos (p i))=i:=by
 obtain ⟨s,hs,he⟩:=Qb1 hk hi hv
 have he':low p hk s=p i:=by rw [Qbg hs,he]
 rw [←he',(low p hk).Qpm hs,he]
private theorem Qnw {n k:ℕ} {p:Word n} (hk:k≤ n) (hq:¬ Qpc (low p hk))
 {a b c d:ℕ} (hab:a< b) (hbc:b< c) (hcd:c< d) (hd:d< n)
 (hba:p b< p a) (had:p a< p d) (hdc:p d< p c) (hcl:p c< k):False:=by
 obtain ⟨a',ha',ha⟩:=Qb1 (p:=p) hk (i:=a) (by omega) (by omega)
 obtain ⟨b',hb',hb⟩:=Qb1 (p:=p) hk (i:=b) (by omega) (by omega)
 obtain ⟨c',hc',hc⟩:=Qb1 (p:=p) hk (i:=c) (by omega) hcl
 obtain ⟨d',hd',he⟩:=Qb1 hk hd (by omega:p d< k)
 apply hq
 refine ⟨a',b',c',d',(Q3 ha' hb').mp (by rwa [ha,hb]),
  (Q3 hb' hc').mp (by rwa [hb,hc]),(Q3 hc' hd').mp (by rwa [hc,he]),
  hd',?_,?_,?_⟩
 · rwa [Qbg hb',Qbg ha',hb,ha]
 · rwa [Qbg ha',Qbg hd',ha,he]
 · rwa [Qbg hd',Qbg hc',he,hc]
private theorem Qnv {n k:ℕ} {p:Word n} (hk:k≤ n) (hq:¬ Qqx (low p hk))
 {a b c d e f:ℕ} (hab:a< b) (hbc:b< c) (hcd:c< d) (hde:d< e)
 (hef:e< f) (hf:f< n) (hbd:p b< p d) (hdf:p d< p f)
 (hfa:p f< p a) (hac:p a< p c) (hce:p c< p e) (hel:p e< k):False:=by
 obtain ⟨a',ha',ha⟩:=Qb1 (p:=p) hk (i:=a) (by omega) (by omega)
 obtain ⟨b',hb',hb⟩:=Qb1 (p:=p) hk (i:=b) (by omega) (by omega)
 obtain ⟨c',hc',hc⟩:=Qb1 (p:=p) hk (i:=c) (by omega) (by omega)
 obtain ⟨d',hd',hd⟩:=Qb1 (p:=p) hk (i:=d) (by omega) (by omega)
 obtain ⟨e',he',he⟩:=Qb1 (p:=p) hk (i:=e) (by omega) hel
 obtain ⟨f',hf',hfv⟩:=Qb1 hk hf (by omega:p f< k)
 apply hq
 refine ⟨a',b',c',d',e',f',(Q3 ha' hb').mp (by rwa [ha,hb]),
  (Q3 hb' hc').mp (by rwa [hb,hc]),(Q3 hc' hd').mp (by rwa [hc,hd]),
  (Q3 hd' he').mp (by rwa [hd,he]),(Q3 he' hf').mp (by rwa [he,hfv]),
  hf',?_,?_,?_,?_,?_⟩
 · rwa [Qbg hb',Qbg hd',hb,hd]
 · rwa [Qbg hd',Qbg hf',hd,hfv]
 · rwa [Qbg hf',Qbg ha',hfv,ha]
 · rwa [Qbg ha',Qbg hc',ha,hc]
 · rwa [Qbg hc',Qbg he',hc,he]
private theorem Qow {k l m:ℕ} {p:Word (k+m+1)} {q:Word k}
 {r:Word (l+1+m)} (hg:Qfs p q r) (hl:Q9 q l) (hr:r (l+m)=l)
 (hinc:LowInc r l) (hq:Qc5 q) (hgr:Qc5 r):Qc5 p:=by
 have hlk:=hl.1
 have hk:k≤ k+m+1:=by omega
 have hlow:Qc5 (low p hk):=by rwa [Qi5 hg hlk hr hinc hk]
 have htail (i:ℕ) (hi:l+m≤ i) (hi':i< k+m):p i< k:=by
  rw [hg.2.1 i hi hi']
  exact q.bound _ (by omega)
 have hc_lt (i j:ℕ) (hi:i< l+m) (hj:j< l+m):p i< p j↔r i< r j:=by
  rw [hg.1 i hi,hg.1 j hj,Qcz hl]
 have hc_low (i:ℕ) (hi:i< l+m):p i< k↔r i< l:=by
  rw [hg.1 i hi,Qek hlk]
 have hc_high (i:ℕ) (hi:i< l+m):k< p i↔l< r i:=by
  have h:Q5 q l l=k:=by rw [Q5,if_neg (by omega)]; omega
  rw [hg.1 i hi]
  conv_lhs=>lhs; rw [←h]
  exact Qcz hl
 have hprefixLow (i j:ℕ) (hij:i< j) (hj:j< l+m)
  (hi':p i< k) (hj':p j< k):p i< p j :=
  (hc_lt i j (by omega) hj).mpr (hinc i j hij (by omega)
    ((hc_low i (by omega)).mp hi') ((hc_low j hj).mp hj'))
 have hne (i:ℕ) (hi:i< k+m):p i≠k:=fun he=>by
  have:=p.inj (by omega:i< k+m+1) (by omega:k+m< k+m+1) (he.trans hg.2.2.symm)
  omega
 constructor
 · rintro ⟨a,b,c,d,hab,hbc,hcd,hd,hba,had,hdc⟩
   by_cases hdc':d< l+m
   · exact hgr.1 ⟨a,b,c,d,hab,hbc,hcd,by omega,
      (hc_lt b a (by omega) (by omega)).mp hba,
      (hc_lt a d (by omega) hdc').mp had,
      (hc_lt d c hdc' (by omega)).mp hdc⟩
   by_cases hlast:d=k+m
   · subst d
     have hck:k< p c:=by rwa [hg.2.2] at hdc
     have hak:p a< k:=by rwa [hg.2.2] at had
     have hcc:c< l+m:=by
      by_contra! h
      have:=htail c h hcd
      omega
     exact hgr.1 ⟨a,b,c,l+m,hab,hbc,hcc,by omega,
      (hc_lt b a (by omega) (by omega)).mp hba,
      by rw [hr]; exact (hc_low a (by omega)).mp hak,
      by rw [hr]; exact (hc_high c hcc).mp hck⟩
   ·
    have hdl:p d< k:=htail d (by omega) (by omega)
    by_cases hcl:p c< k
    · exact Qnw hk hlow.1 hab hbc hcd hd hba had hdc hcl
    · have hcc:c< l+m:=by
       by_contra! h
       exact hcl (htail c h (by omega))
      have:=hprefixLow a b hab (by omega) (by omega) (by omega)
      omega
 · rintro ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,hf,hbd,hdf,hfa,hac,hce⟩
   by_cases hfc:f< l+m
   · exact hgr.2 ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,by omega,
      (hc_lt b d (by omega) (by omega)).mp hbd,(hc_lt d f (by omega) hfc).mp hdf,
      (hc_lt f a hfc (by omega)).mp hfa,(hc_lt a c (by omega) (by omega)).mp hac,
      (hc_lt c e (by omega) (by omega)).mp hce⟩
   by_cases hec:e< l+m
   ·
    have hdf':p d< k:=by
     by_cases hlast:f=k+m
     · rwa [hlast,hg.2.2] at hdf
     · have:=htail f (by omega) (by omega)
       omega
    have hfa':k< p a:=by
     by_contra! h
     have hne':=hne a (by omega)
     have:=hprefixLow a b hab (by omega) (by omega) (by omega)
     omega
    exact hgr.2 ⟨a,b,c,d,e,l+m,hab,hbc,hcd,hde,hec,by omega,
     (hc_lt b d (by omega) (by omega)).mp hbd,by rw [hr]; exact (hc_low d (by omega)).mp hdf',
     by rw [hr]; exact (hc_high a (by omega)).mp hfa',
     (hc_lt a c (by omega) (by omega)).mp hac,(hc_lt c e (by omega) hec).mp hce⟩
   · exact Qnv hk hlow.2 hab hbc hcd hde hef hf hbd hdf hfa hac hce
      (htail e (by omega) (by omega))
private noncomputable def Qc3 {k:ℕ} (q:Word k) (l v:ℕ):ℕ :=
 if v< k then q.pos v else v-(k-l)
private theorem Qeg {k l m i:ℕ} {p:Word (k+m+1)} {hk:k≤ k+m+1}
 (hl:l≤ k) (hp:p (k+m)=k)
 (htail:∀ s,l≤ s→ s< k→ Q8 p hk s=m+s)
 (hi:i< l+1+m) (hv:p (Qb5 k l m i)< k) :
 (low p hk).pos (p (Qb5 k l m i))< l:=by
 let s:=(low p hk).pos (p (Qb5 k l m i))
 have hs:s< k:=(low p hk).Qgb hv
 have hpos:Q8 p hk s=Qb5 k l m i:=Qg1 hk (Qc1 hl hi) hv
 by_contra! h
 change l≤ s at h
 rw [htail s h hs,Qb5] at hpos
 split at hpos<;> omega
private theorem Qid {k l v:ℕ} {q:Word k} (hl:l≤ k)
 (hr:v< k→ q.pos v< l):Q5 q l (Qc3 q l v)=v:=by
 by_cases hv:v< k
 · rw [Qc3,if_pos hv,Q5,if_pos (hr hv),q.Qfa hv]
 · have h:¬ v-(k-l)< l:=by omega
   rw [Qc3,if_neg hv,Q5,if_neg h]
   omega
private noncomputable def contract {k l m:ℕ} (p:Word (k+m+1)) (hk:k≤ k+m+1)
 (hl:l≤ k) (hp:p (k+m)=k)
 (htail:∀ s,l≤ s→ s< k→ Q8 p hk s=m+s):Word (l+1+m) :=
 Word.ofFun (fun i=>Qc3 (low p hk) l (p (Qb5 k l m i)))
  (by
    intro i hi
    have hbound:=p.bound _ (Qc1 hl hi)
    unfold Qc3
    split
    · have:=Qeg hl hp htail hi (by assumption)
      omega
    · omega)
  (by
    intro i j hi hj he
    have hleft:=Qid hl (Qeg hl hp htail hi)
    have hright:=Qid hl (Qeg hl hp htail hj)
    rw [he,hright] at hleft
    have h:=p.inj (Qc1 hl hj) (Qc1 hl hi) hleft
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (ne_of_lt (Qfm hl hij hj) h.symm).elim
    · exact hij
    · exact (ne_of_lt (Qfm hl hij hi) h).elim)
private theorem Qeq {k l m i:ℕ} {p:Word (k+m+1)} {hk:k≤ k+m+1}
 {hl:l≤ k} {hp:p (k+m)=k}
 {htail:∀ s,l≤ s→ s< k→ Q8 p hk s=m+s} (hi:i< l+1+m) :
 contract p hk hl hp htail i=Qc3 (low p hk) l (p (Qb5 k l m i)) :=
 Word.Qb6 hi
private theorem Qgh {k l m:ℕ} {p:Word (k+m+1)} {hk:k≤ k+m+1}
 {hl:l≤ k} {hp:p (k+m)=k}
 {htail:∀ s,l≤ s→ s< k→ Q8 p hk s=m+s} :
 contract p hk hl hp htail (l+m)=l:=by
 rw [Qeq (by omega),Qb5,if_neg (by omega),hp,Qc3,if_neg (by omega)]
 omega
private theorem Qf4 {k l m:ℕ} {p:Word (k+m+1)} {hk:k≤ k+m+1}
 {hl:l≤ k} {hp:p (k+m)=k}
 (htail:∀ s,l≤ s→ s< k→ Q8 p hk s=m+s) :
 Qfs p (low p hk) (contract p hk hl hp htail):=by
 refine ⟨fun i hi=>?_,fun i hi hi'=>?_,hp⟩
 · have hi':i< l+1+m:=by omega
   have hv:=Qid hl (Qeg hl hp htail hi')
   rw [Qeq hi']
   simpa only [Qb5,if_pos hi] using hv.symm
 · rw [Qbg (by omega),htail (i-m) (by omega) (by omega)]
   congr 1
   omega
private theorem Qk7 {k l m:ℕ} {p:Word (k+m+1)} {hk:k≤ k+m+1}
 {hl:l≤ k} {hp:p (k+m)=k}
 (htail:∀ s,l≤ s→ s< k→ Q8 p hk s=m+s) :
 LowInc (contract p hk hl hp htail) l:=by
 intro i j hij hj hi' hj'
 have hi:i< l+1+m:=by omega
 have hgi:=(Qf4 htail (hp:=hp) (hl:=hl)).values hl Qgh hi
 have hgj:=(Qf4 htail (hp:=hp) (hl:=hl)).values hl Qgh hj
 have hpi:p (Qb5 k l m i)< k:=by rw [hgi,Qek hl]; exact hi'
 have hpj:p (Qb5 k l m j)< k:=by rw [hgj,Qek hl]; exact hj'
 rw [Qeq hi,Qeq hj,Qc3,if_pos hpi,Qc3,if_pos hpj]
 apply (Q3 ((low p hk).Qgb hpi) ((low p hk).Qgb hpj)).mp
 rw [Qg1 hk (Qc1 hl hi) hpi,Qg1 hk (Qc1 hl hj) hpj]
 exact Qfm hl hij hj
private theorem Qdj {n:ℕ} (p:Word n):∃ l,¬ Q9 p (l+1) :=
 ⟨n,fun h=>by have:=h.1; omega⟩
private noncomputable def Qgo {n:ℕ} (p:Word n):ℕ:=by
 classical
 exact Nat.find (Qdj p)
private theorem Qhf {n:ℕ} (p:Word n) :
 Q9 p (Qgo p)∧¬ Q9 p (Qgo p+1):=by
 classical
 unfold Qgo
 refine ⟨?_,Nat.find_spec (Qdj p)⟩
 generalize he:Nat.find (Qdj p)=l
 rcases l with _ | l
 · exact ⟨Nat.zero_le _,fun _ _ _ h=>(Nat.not_lt_zero _ h).elim⟩
 · by_contra h
   have:=Nat.find_min' (Qdj p) h
   omega
private theorem Qjn {n a b:ℕ} {p:Word n}
 (ha:Q9 p a) (ha':¬ Q9 p (a+1))
 (hb:Q9 p b) (hb':¬ Q9 p (b+1)):a=b:=by
 rcases lt_trichotomy a b with h | h | h
 · exact (ha' (hb.mono (by omega))).elim
 · exact h
 · exact (hb' (ha.mono (by omega))).elim
private abbrev Last (n k w:ℕ) :=
 {p:Word (n+1) // Qc5 p∧Q9 p w∧p n=k}
private theorem Qod (n w:ℕ) :
 Nat.card (H (n+1) w) =∑k:Fin (n+1),Nat.card (Last n k.val w):=by
 let f (p:H (n+1) w):Fin (n+1):=⟨p.val n,p.val.bound _ (by omega)⟩
 let e (k:Fin (n+1)):{p:H (n+1) w // f p=k} ≃ Last n k.val w :=
  { toFun:=fun p=>⟨p.val.val,p.val.property.1,p.val.property.2,
     congrArg Fin.val p.property⟩
    invFun:=fun p=>⟨⟨p.val,p.property.1,p.property.2.1⟩,Fin.ext p.property.2.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 rw [←Nat.card_sigma]
 exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e))
private noncomputable def Qf2 {k l m w:ℕ} (hm:0< m)
 (q:Exact k l) (r:Core l m w):Last (k+m) k w :=
 let p:=glue q.property.2.1 r.property.2.1
 let hg:=Qk1 q.property.2.1 r.property.2.1
 ⟨p, Qow hg q.property.2.1 r.property.2.1 r.property.2.2.1 q.property.1 r.property.1,
   (Qi0 hg q.property.2.1 r.property.2.1 hm).mpr r.property.2.2.2,hg.2.2⟩
private theorem Qf1 {k l m w:ℕ} (hm:0< m) (q:Exact k l) (r:Core l m w) :
 Qfs (Qf2 hm q r).val q.val r.val :=
 Qk1 q.property.2.1 r.property.2.1
private noncomputable def Qk3 {k m w:ℕ} (hm:0< m)
 (x:Σ l:Fin (k+1),Exact k l.val × Core l.val m w):Last (k+m) k w :=
 Qf2 hm x.2.1 x.2.2
private theorem Qly {k m w:ℕ} (hm:0< m) :
 Function.Injective (Qk3 (k:=k) (w:=w) hm):=by
 rintro ⟨a,qa,ra⟩ ⟨b,qb,rb⟩ h
 have hp:=congrArg Subtype.val h
 change (Qf2 hm qa ra).val=(Qf2 hm qb rb).val at hp
 have hga:=Qf1 hm qa ra
 have hgb:=Qf1 hm qb rb
 have hk:k≤ k+m+1:=by omega
 have hqa:=Qi5 hga qa.property.2.1.1 ra.property.2.1 ra.property.2.2.1 hk
 have hqb:=Qi5 hgb qb.property.2.1.1 rb.property.2.1 rb.property.2.2.1 hk
 have hq:qa.val=qb.val:=hqa.symm.trans ((congrArg (fun p=>low p hk) hp).trans hqb)
 have he:a=b:=Fin.ext
  (Qjn qa.property.2.1 qa.property.2.2
    (hq ▸ qb.property.2.1) (hq ▸ qb.property.2.2))
 subst b
 have hr:ra.val=rb.val:=by
  apply Word.ext
  intro i hi
  apply Qil qa.property.2.1
  rw [←hga.values qa.property.2.1.1 ra.property.2.1 hi,hp,hq,
   ← hgb.values qb.property.2.1.1 rb.property.2.1 hi]
 exact congrArg (Sigma.mk a) (Prod.ext (Subtype.ext hq) (Subtype.ext hr))
private theorem Qk2 {k m w:ℕ} (hm:0< m) :
 Function.Surjective (Qk3 (k:=k) (w:=w) hm):=by
 intro p
 let hk:k≤ k+m+1:=by omega
 let q:=low p.val hk
 let l:=Qgo q
 have hl:Q9 q l:=(Qhf q).1
 have hl':¬ Q9 q (l+1):=(Qhf q).2
 have hlk:l≤ k:=hl.1
 have hp:=p.property.2.2
 have htail:=Qiv p.property.1.1 hp hl hl'
 let r:=contract p.val hk hlk hp htail
 have hr:r (l+m)=l:=Qgh
 have hgr:Qfs p.val q r:=Qf4 htail
 let qe:Exact k l:=⟨q,Qqq hk p.property.1,hl,hl'⟩
 let re:Core l m w:=⟨r,Qpw hgr hl hr p.property.1,hr,
  Qk7 htail,(Qi0 hgr hl hr hm).mp p.property.2.1⟩
 refine ⟨⟨⟨l,by omega⟩,qe,re⟩,?_⟩
 apply Subtype.ext
 apply Word.ext
 intro i hi
 change (Qf2 hm qe re).val i=p.val i
 have hgl:Qfs (Qf2 hm qe re).val q r:=Qf1 hm qe re
 by_cases hic:i< l+m
 · rw [hgl.1 i hic,hgr.1 i hic]
 · by_cases hit:i< k+m
   · rw [hgl.2.1 i (by omega) hit,hgr.2.1 i (by omega) hit]
   · have he:i=k+m:=by omega
     rw [he,hgl.2.2,hgr.2.2]
private theorem Qk9 {k m w:ℕ} (hm:0< m) :
 Nat.card (Last (k+m) k w) =
  ∑ l:Fin (k+1),Nat.card (Exact k l.val)*Nat.card (Core l.val m w):=by
 rw [←Nat.card_congr (Equiv.ofBijective _ ⟨Qly hm,Qk2 hm⟩)]
 rw [Nat.card_sigma]
 simp only [Nat.card_prod]
private theorem Qo4 (k l:ℕ) :
 (Nat.card (Exact k l):ℤ)=Nat.card (H k l)-Nat.card (H k (l+1)):=by
 classical
 let e : H k l ≃ H k (l+1) ⊕ Exact k l :=
  { toFun:=fun p=>if h:Q9 p.val (l+1) then Sum.inl ⟨p.val,p.property.1,h⟩
     else Sum.inr ⟨p.val,p.property.1,p.property.2,h⟩
    invFun:=fun s=>s.elim
     (fun p=>⟨p.val,p.property.1,p.property.2.mono (by omega)⟩)
     (fun p=>⟨p.val,p.property.1,p.property.2.1⟩)
    left_inv:=by
     intro p
     dsimp only
     split<;> rfl
    right_inv:=by
     intro p
     cases p with
     | inl p=>exact dif_pos p.property.2
     | inr p=>exact dif_neg p.property.2.2 }
 have he:=Nat.card_congr e
 rw [Nat.card_sum] at he
 omega
private def Qbm {n s:ℕ} (j:ℕ) (p:Word n) (q:Word s):Prop :=
 (∀ i,i< j→ p i=i)∧(∀ i,i< s→ p (j+i)=j+q i)
private theorem Qbm.shifted {n s j:ℕ} {p:Word n} {q:Word s}
 (h:Qbm j p q) (hn:n=j+s) {i:ℕ} (hi:j≤ i) (hi':i< n) :
 p i=j+q (i-j):=by
 have he:j+(i-j)=i:=by omega
 calc
  p i=p (j+(i-j)):=congrArg p he.symm
  _=j+q (i-j):=h.2 (i-j) (by omega)
private theorem Qbm.Qqo {n s j:ℕ} {p p':Word n} {q:Word s}
 (h:Qbm j p q) (h':Qbm j p' q) (hn:n=j+s):p=p':=by
 apply Word.ext
 intro i hi
 by_cases hj:i< j
 · rw [h.1 i hj,h'.1 i hj]
 · rw [h.shifted hn (by omega) hi,h'.shifted hn (by omega) hi]
private theorem Qbm.Qqd {n s j:ℕ} {p:Word n} {q q':Word s}
 (h:Qbm j p q) (h':Qbm j p q'):q=q':=by
 apply Word.ext
 intro i hi
 have he:=(h.2 i hi).symm.trans (h'.2 i hi)
 omega
private def Qlb {n s j:ℕ} (hn:n=j+s) (q:Word s):Word n :=
 Word.ofFun (fun i=>if i< j then i else j+q (i-j))
  (by
    intro i hi
    split
    · exact hi
    · have:=q.bound (i-j) (by omega)
      omega)
  (by
    intro i t hi ht he
    by_cases hj:i< j<;> by_cases ht':t< j
    · rwa [if_pos hj,if_pos ht'] at he
    · simp only [if_pos hj,if_neg ht'] at he
      omega
    · simp only [if_neg hj,if_pos ht'] at he
      omega
    · simp only [if_neg hj,if_neg ht'] at he
      have:=q.inj (by omega:i-j< s) (by omega:t-j< s) (by omega)
      omega)
private theorem Qf6 {n s j:ℕ} (hn:n=j+s) (q:Word s) :
 Qbm j (Qlb hn q) q:=by
 constructor
 · intro i hi
   rw [Qlb,Word.Qb6 (by omega),if_pos hi]
 · intro i hi
   rw [Qlb,Word.Qb6 (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
private theorem Qg0 {n j:ℕ} {p:Word n} (hj:j≤ n)
 (hp:∀ i,i< j→ p i=i) {a:ℕ} (ha:j≤ a) (ha':a< n):j≤ p a:=by
 by_contra! h
 have he:=p.inj ha' (h.trans_le hj) (hp _ h).symm
 omega
private def Ql2 {n s j:ℕ} (hn:n=j+s) (p:Word n)
 (hp:∀ i,i< j→ p i=i):Word s :=
 Word.ofFun (fun t=>p (j+t)-j)
  (by
    intro t ht
    have:=p.bound (j+t) (by omega)
    omega)
  (by
    intro i t hi ht he
    have h₁:=Qg0 (by omega) hp (by omega:j≤ j+i) (by omega)
    have h₂:=Qg0 (by omega) hp (by omega:j≤ j+t) (by omega)
    have he':j+i=j+t :=
     p.inj (by omega:j+i< n) (by omega:j+t< n) (by omega)
    omega)
private theorem Qg8 {n s j:ℕ} (hn:n=j+s) (p:Word n)
 (hp:∀ i,i< j→ p i=i):Qbm j p (Ql2 hn p hp):=by
 refine ⟨hp,fun i hi=>?_⟩
 have:=Qg0 (by omega) hp (by omega:j≤ j+i) (by omega)
 rw [Ql2,Word.Qb6 hi]
 omega
private theorem Qbm.lt_of_lt {n s j:ℕ} {p:Word n} {q:Word s}
 (h:Qbm j p q) (hn:n=j+s) {a b:ℕ} (ha:a< j) (hab:a< b)
 (hb:b< n):p a< p b:=by
 rw [h.1 a ha]
 by_cases hb':b< j
 · rwa [h.1 b hb']
 · rw [h.shifted hn (by omega) hb]
   omega
private theorem Qbm.good_iff {n s j:ℕ} {p:Word n} {q:Word s}
 (h:Qbm j p q) (hn:n=j+s):Qc5 p↔Qc5 q:=by
 constructor
 · intro hp
   apply Qei hp (j+·) (fun _ _ hlt _=>Nat.add_lt_add_left hlt _)
    (fun _ _=>by omega)
   intro a b ha hb
   rw [h.2 a ha,h.2 b hb,Nat.add_lt_add_iff_left]
 · intro hq
   have hc (a b:ℕ) (ha:j≤ a) (ha':a< n) (hb:j≤ b) (hb':b< n) :
    p a< p b↔q (a-j)< q (b-j):=by
    rw [h.shifted hn ha ha',h.shifted hn hb hb',Nat.add_lt_add_iff_left]
   constructor
   · rintro ⟨a,b,c,d,hab,hbc,hcd,hd,hba,had,hdc⟩
     have ha:j≤ a:=by
      by_contra! ha
      have:=h.lt_of_lt hn ha hab (by omega)
      omega
     exact hq.1 ⟨a-j,b-j,c-j,d-j,by omega,by omega,by omega,by omega,
      (hc b a (by omega) (by omega) ha (by omega)).mp hba,
      (hc a d ha (by omega) (by omega) hd).mp had,
      (hc d c (by omega) hd (by omega) (by omega)).mp hdc⟩
   · rintro ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,hf,hbd,hdf,hfa,hac,hce⟩
     have ha:j≤ a:=by
      by_contra! ha
      have:=h.lt_of_lt hn ha hab (by omega)
      omega
     exact hq.2 ⟨a-j,b-j,c-j,d-j,e-j,f-j,by omega,by omega,by omega,
      by omega,by omega,by omega,
      (hc b d (by omega) (by omega) (by omega) (by omega)).mp hbd,
      (hc d f (by omega) (by omega) (by omega) hf).mp hdf,
      (hc f a (by omega) hf ha (by omega)).mp hfa,
      (hc a c ha (by omega) (by omega) (by omega)).mp hac,
      (hc c e (by omega) (by omega) (by omega) (by omega)).mp hce⟩
private theorem Qbm.prefix_iff {n s j w:ℕ} {p:Word n} {q:Word s}
 (h:Qbm j p q) (hn:n=j+s):Q9 p w↔Q9 q (w-j):=by
 constructor
 · rintro ⟨hw,hp⟩
   refine ⟨by omega,fun a b hab hb=>?_⟩
   have hl:=hp (j+a) (j+b) (by omega) (by omega)
   rw [h.2 a (by omega),h.2 b (by omega)] at hl
   omega
 · rintro ⟨hw,hq⟩
   refine ⟨by omega,fun a b hab hb=>?_⟩
   by_cases ha:a< j
   · exact h.lt_of_lt hn ha hab (by omega)
   · rw [h.shifted hn (by omega) (by omega),h.shifted hn (i:=b) (by omega) (by omega),
      Nat.add_lt_add_iff_left]
     exact hq _ _ (by omega) (by omega)
private theorem Qbm.Qq3 {n s j l:ℕ} {p:Word n} {q:Word s}
 (h:Qbm j p q) (hn:n=j+s) (hj:j≤ l):LowInc p l↔LowInc q (l-j):=by
 constructor
 · intro hp a b hab hb ha' hb'
   have hpa:=h.2 a (by omega)
   have hpb:=h.2 b hb
   have hl:=hp (j+a) (j+b) (by omega) (by omega) (by omega) (by omega)
   omega
 · intro hq a b hab hb ha' hb'
   by_cases ha:a< j
   · exact h.lt_of_lt hn ha hab hb
   · have hpa:=h.shifted hn (by omega:j≤ a) (by omega)
     have hpb:=h.shifted hn (by omega:j≤ b) hb
     have hl:=hq (a-j) (b-j) (by omega) (by omega) (by omega) (by omega)
     omega
private def Qh3 {n:ℕ} (p:Word n) (l j:ℕ):Prop :=
 (∀ i,i< j→ p i=i)∧(j< l→ p j≠j)
private theorem Qhy {n:ℕ} (p:Word n) (l:ℕ):∃ j,l≤ j∨p j≠j :=
 ⟨l,Or.inl le_rfl⟩
private noncomputable def Qfg {n:ℕ} (p:Word n) (l:ℕ):ℕ:=by
 classical
 exact Nat.find (Qhy p l)
private theorem Qeh {n:ℕ} (p:Word n) (l:ℕ) :
 Qfg p l≤ l∧Qh3 p l (Qfg p l):=by
 classical
 have h:=Qhy p l
 unfold Qfg
 refine ⟨Nat.find_min' h (Or.inl le_rfl),?_,?_⟩
 · intro i hi
   by_contra hne
   have:=Nat.find_min' h (Or.inr hne)
   omega
 · intro hlt
   exact (Nat.find_spec h).resolve_left (by omega)
private theorem Qlv {n l a b:ℕ} {p:Word n} (ha:a≤ l) (hb:b≤ l)
 (h₁:Qh3 p l a) (h₂:Qh3 p l b):a=b:=by
 rcases lt_trichotomy a b with h | h | h
 · exact (h₁.2 (by omega) (h₂.1 a h)).elim
 · exact h
 · exact (h₂.2 (by omega) (h₁.1 b h)).elim
private theorem Qbm.Qnj {l m j w:ℕ} {p:Word (l+1+m)}
 {q:Word (l-j+1+m)} (h:Qbm j p q) (hj:j≤ l) :
 (Qc5 p∧p (l+m)=l∧LowInc p l∧Q9 p w∧Qh3 p l j) ↔
 (Qc5 q∧q (l-j+m)=l-j∧LowInc q (l-j) ∧
   (0< l-j→ q 0≠0)∧Q9 q (w-j)):=by
 have hn:l+1+m=j+(l-j+1+m):=by omega
 have hlast:p (l+m)=j+q (l-j+m):=by
  have he:j+(l-j+m)=l+m:=by omega
  rw [←he]
  exact h.2 _ (by omega)
 have hfirst:p j=j+q 0:=by
  simpa only [Nat.add_zero] using h.2 0 (by omega)
 have h₁:=h.good_iff hn
 have h₂:=h.prefix_iff (w:=w) hn
 have h₃:=h.Qq3 hn hj
 constructor
 · rintro ⟨hp,hp',hp'',hw,hlead⟩
   exact ⟨h₁.mp hp,by omega,h₃.mp hp'',fun hlt he=>hlead.2 (by omega) (by omega),h₂.mp hw⟩
 · rintro ⟨hq,hq',hq'',hs,hw⟩
   exact ⟨h₁.mpr hq,by omega,h₃.mpr hq'',h₂.mpr hw,
    h.1,fun hlt he=>hs (by omega) (by omega)⟩
private noncomputable def Qm9 {l m j w:ℕ} (hj:j≤ l) :
 {p:Core l m w // Qh3 p.val l j} ≃ U (l-j) m (w-j):=by
 have hn:l+1+m=j+(l-j+1+m):=by omega
 refine
  { toFun := fun p=>⟨Ql2 hn p.val.val p.property.1,
     ((Qg8 hn p.val.val p.property.1).Qnj hj).mp
       ⟨p.val.property.1, p.val.property.2.1,p.val.property.2.2.1,
         p.val.property.2.2.2,p.property⟩⟩
    invFun:=fun q =>
     let h:=((Qf6 hn q.val).Qnj hj).mpr q.property
     ⟨⟨Qlb hn q.val,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩
    left_inv:=?_
    right_inv:=?_ }
 · intro p
   apply Subtype.ext
   apply Subtype.ext
   exact (Qf6 hn _).Qqo (Qg8 hn p.val.val p.property.1) hn
 · intro q
   apply Subtype.ext
   exact (Qg8 hn _ (Qf6 hn q.val).1).Qqd (Qf6 hn q.val)
private theorem Qp7 (l m w:ℕ) :
 Nat.card (Core l m w) =∑j:Fin (l+1),Nat.card (U (l-j.val) m (w-j.val)):=by
 let f (p:Core l m w):Fin (l+1) :=
  ⟨Qfg p.val l,by have:=(Qeh p.val l).1; omega⟩
 let e (j:Fin (l+1)):{p:Core l m w // f p=j} ≃ U (l-j.val) m (w-j.val) :=
  (Equiv.subtypeEquivRight (fun p=>by
    constructor
    · intro he
      have hval:Qfg p.val l=j.val:=congrArg Fin.val he
      rw [←hval]
      exact (Qeh p.val l).2
    · intro hp
      exact Fin.ext (Qlv (Qeh p.val l).1 (by omega)
       (Qeh p.val l).2 hp))).trans (Qm9 (by omega))
 rw [←Nat.card_sigma]
 exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e))
private def Qh4 {n:ℕ} (p:Word (n+1)) (q:Word n):Prop :=
 p n=n∧∀ i,i< n→ p i=q i
private def Qen {n:ℕ} (q:Word n):Word (n+1) :=
 Word.ofFun (fun i=>if i< n then q i else n)
  (by
    intro i hi
    split
    · exact Nat.lt_succ_of_lt (q.bound _ (by assumption))
    · omega)
  (by
    intro i j hi hj he
    by_cases hi':i< n<;> by_cases hj':j< n
    · exact q.inj hi' hj' (by simpa only [if_pos hi',if_pos hj'] using he)
    · have:=q.bound i hi'
      simp only [if_pos hi',if_neg hj'] at he
      omega
    · have:=q.bound j hj'
      simp only [if_neg hi',if_pos hj'] at he
      omega
    · omega)
private theorem Qdb {n:ℕ} (q:Word n):Qh4 (Qen q) q :=
 ⟨by rw [Qen,Word.Qb6 (by omega),if_neg (by omega)],
   fun i hi=>by rw [Qen,Word.Qb6 (by omega),if_pos hi]⟩
private def Qjg {n:ℕ} (p:Word (n+1)) (hlast:p n=n):Word n :=
 Word.ofFun p
  (by
    intro i hi
    have hb:=p.bound i (by omega)
    by_contra! h
    have he:p i=p n:=by omega
    have:=p.inj (by omega:i< n+1) (by omega:n< n+1) he
    omega)
  (fun _ _ hi hj he=>p.inj (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) he)
private theorem Qg9 {n:ℕ} (p:Word (n+1)) (hlast:p n=n) :
 Qh4 p (Qjg p hlast) :=
 ⟨hlast,fun _ hi=>(Word.Qb6 hi).symm⟩
private theorem Qh4.good_iff {n:ℕ} {p:Word (n+1)} {q:Word n}
 (h:Qh4 p q):Qc5 p↔Qc5 q:=by
 constructor
 · intro hp
   apply Qei hp id (fun _ _=>fun hlt _=>hlt) (fun _ _=>by dsimp; omega)
   intro a b ha hb
   dsimp
   rw [h.2 a ha,h.2 b hb]
 · intro hq
   constructor
   · rintro ⟨a,b,c,d,hab,hbc,hcd,hd,hba,had,hdc⟩
     have hd':d< n:=by
      by_contra! hd'
      have he:d=n:=by omega
      have:=p.bound c (by omega)
      rw [he,h.1] at hdc
      omega
     exact hq.1 ⟨a,b,c,d,hab,hbc,hcd,hd',
      by rwa [←h.2 b (by omega),← h.2 a (by omega)],
      by rwa [←h.2 a (by omega),← h.2 d hd'],
      by rwa [←h.2 d hd',← h.2 c (by omega)]⟩
   · rintro ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,hf,hbd,hdf,hfa,hac,hce⟩
     have hf':f< n:=by
      by_contra! hf'
      have he:f=n:=by omega
      have:=p.bound a (by omega)
      rw [he,h.1] at hfa
      omega
     exact hq.2 ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,hf',
      by rwa [←h.2 b (by omega),← h.2 d (by omega)],
      by rwa [←h.2 d (by omega),← h.2 f hf'],
      by rwa [←h.2 f hf',← h.2 a (by omega)],
      by rwa [←h.2 a (by omega),← h.2 c (by omega)],
      by rwa [←h.2 c (by omega),← h.2 e (by omega)]⟩
private theorem Qh4.prefix_iff {n w:ℕ} {p:Word (n+1)} {q:Word n}
 (h:Qh4 p q) (hw:w≠n+1):Q9 p w↔Q9 q w:=by
 constructor
 · rintro ⟨hw',hp⟩
   exact ⟨by omega,fun a b hab hb=>by
    rw [←h.2 a (by omega),← h.2 b (by omega)]
    exact hp a b hab hb⟩
 · rintro ⟨hw',hq⟩
   exact ⟨by omega,fun a b hab hb=>by
    rw [h.2 a (by omega),h.2 b (by omega)]
    exact hq a b hab hb⟩
private def Qqm {n w:ℕ} (hw:w≠n+1) :
 Last n n w ≃ H n w where
 toFun p :=
  let h:=Qg9 p.val p.property.2.2
  ⟨Qjg p.val p.property.2.2,h.good_iff.mp p.property.1,(h.prefix_iff hw).mp p.property.2.1⟩
 invFun q :=
  let h:=Qdb q.val
  ⟨Qen q.val,h.good_iff.mpr q.property.1,(h.prefix_iff hw).mpr q.property.2,h.1⟩
 left_inv p:=by
  apply Subtype.ext
  apply Word.ext
  intro i hi
  change Qen (Qjg p.val p.property.2.2) i=p.val i
  by_cases h:i< n
  · rw [(Qdb _).2 i h,← (Qg9 p.val p.property.2.2).2 i h]
  · have he:i=n:=by omega
    rw [he,(Qdb _).1,p.property.2.2]
 right_inv q:=by
  apply Subtype.ext
  apply Word.ext
  intro i hi
  change Qjg (Qen q.val) (Qdb q.val).1 i=q.val i
  rw [←(Qg9 (Qen q.val) (Qdb q.val).1).2 i hi,
   (Qdb q.val).2 i hi]
private def identity (n:ℕ):Word n:=Word.ofFun id (fun _ h=>h) (fun _ _ _ _ h=>h)
private theorem Qcl {n i:ℕ} (hi:i< n):identity n i=i:=Word.Qb6 hi
private theorem Qmt (n:ℕ):Qc5 (identity n):=by
 constructor
 · rintro ⟨a,b,c,d,hab,hbc,hcd,hd,hba,_⟩
   rw [Qcl (by omega),Qcl (by omega)] at hba
   omega
 · rintro ⟨a,b,c,d,e,f,hab,hbc,hcd,hde,hef,hf,hbd,hdf,hfa,_⟩
   rw [Qcl (by omega),Qcl (by omega)] at hfa
   omega
private theorem Qk0 (n:ℕ):Q9 (identity n) n :=
 ⟨le_rfl,fun _ _ hab hb=>by rwa [Qcl (by omega),Qcl hb]⟩
private theorem Qn6 {n:ℕ} {p:Word n} (hp:Q9 p n):p=identity n:=by
 have hm:StrictMono (p.toPerm:Fin n→ Fin n) :=
  fun a b hab=>hp.2 a.val b.val hab b.isLt
 have he:(p.toPerm:Fin n→ Fin n)=id:=(hm.range_inj strictMono_id).mp
  (p.toPerm.surjective.range_eq.trans Set.range_id.symm)
 exact Word.ext (fun i hi=>by
  have hh:=congrFun he (⟨i,hi⟩:Fin n)
  exact (congrArg Fin.val hh).trans (Qcl hi).symm)
private theorem Qqt (n w:ℕ) :
 Nat.card (Last n n w)=if w=n+1 then 1 else Nat.card (H n w):=by
 by_cases hw:w=n+1
 · subst w
   rw [if_pos rfl,Nat.card_eq_one_iff_exists]
   refine ⟨⟨identity (n+1),Qmt _,Qk0 _,Qcl (by omega)⟩,?_⟩
   intro p
   exact Subtype.ext (Qn6 p.property.2.1)
 · rw [if_neg hw]
   exact Nat.card_congr (Qqm hw)
private theorem Qk8 (n w:ℕ) :
 (Nat.card (H (n+1) w):ℤ)=(if w=n+1 then 1 else (Nat.card (H n w):ℤ)) +
   ∑ k ∈ Finset.range n,∑ l∈Finset.range (k+1),
     ((Nat.card (H k l):ℤ)-Nat.card (H k (l+1))) *
       ∑ j∈Finset.range (l+1),(Nat.card (U (l-j) (n-k) (w-j)):ℤ):=by
 rw [Qod,Fin.sum_univ_castSucc]
 push_cast
 change (∑ k:Fin n,(Nat.card (Last n k.val w):ℤ))+(Nat.card (Last n n w):ℤ)=_
 rw [add_comm,Qqt,Fin.sum_univ_eq_sum_range (fun k=>(Nat.card (Last n k w):ℤ))]
 have hmax:((if w=n+1 then 1 else Nat.card (H n w):ℕ):ℤ) =
  (if w=n+1 then 1 else (Nat.card (H n w):ℤ)):=by split<;> simp
 rw [hmax]
 congr 1
 refine Finset.sum_congr rfl fun k hk=>?_
 have hkn:=Finset.mem_range.mp hk
 have hcard:Nat.card (Last n k w) =
  ∑ l:Fin (k+1),Nat.card (Exact k l.val)*Nat.card (Core l.val (n-k) w):=by
  have he:k+(n-k)=n:=by omega
  simpa only [he] using (Qk9 (k:=k) (m:=n-k) (w:=w) (by omega))
 rw [hcard]
 push_cast
 rw [Fin.sum_univ_eq_sum_range
  (fun l=>(Nat.card (Exact k l):ℤ)*(Nat.card (Core l (n-k) w):ℤ))]
 refine Finset.sum_congr rfl fun l _=>?_
 rw [Qo4,Qp7]
 push_cast
 rw [Fin.sum_univ_eq_sum_range (fun j=>(Nat.card (U (l-j) (n-k) (w-j)):ℤ))]
end A022558LastValue
open A022558LastValue in
theorem Qle:OMA.R_oeis_a022558_R1_H2_R1.H1:=by
 intro h u hh hu n w
 have hh' (a b:ℕ):h a b=Nat.card (H a b):=by rw [Qrl,hh]
 have hu' (a b c:ℕ):u a b c=Nat.card (U a b c):=by rw [Qrk,hu]
 simpa only [hh',hu'] using Qk8 n w
end
section
namespace A022558H2
open Equiv
def ins {n:ℕ} (a b:Fin (n+1)) (σ:Perm (Fin n)):Perm (Fin (n+1)) :=
 (finSuccEquiv' a).trans ((Equiv.optionCongr σ).trans (finSuccEquiv' b).symm)
def del {n:ℕ} (a b:Fin (n+1)) (τ:Perm (Fin (n+1))):Perm (Fin n) :=
 Equiv.removeNone ((finSuccEquiv' a).symm.trans (τ.trans (finSuccEquiv' b)))
lemma Qg3 {n:ℕ} (a b:Fin (n+1)) (σ:Perm (Fin n)):ins a b σ a=b:=by
 simp [ins,finSuccEquiv'_at,finSuccEquiv'_symm_none]
lemma Qbi {n:ℕ} (a b:Fin (n+1)) (σ:Perm (Fin n)) (i:Fin n) :
 ins a b σ (a.succAbove i)=b.succAbove (σ i):=by
 simp [ins,finSuccEquiv'_succAbove,finSuccEquiv'_symm_some]
lemma Qok {n:ℕ} (a b:Fin (n+1)) (τ:Perm (Fin (n+1))) (h:τ a=b) :
 ins a b (del a b τ)=τ:=by
 ext1 x
 rcases Fin.eq_self_or_eq_succAbove a x with rfl | ⟨i,rfl⟩
 · rw [Qg3,h]
 · rw [Qbi]
   have hne:τ (a.succAbove i)≠b:=by
    rw [←h]
    exact fun he=>Fin.succAbove_ne a i (τ.injective he)
   have hsome:∃ y,((finSuccEquiv' a).symm.trans (τ.trans (finSuccEquiv' b))) (some i)=some y:=by
    simp only [Equiv.trans_apply,finSuccEquiv'_symm_some]
    cases hc:finSuccEquiv' b (τ (a.succAbove i)) with
    | none=>exact absurd ((finSuccEquiv'_eq_none).1 hc).symm hne
    | some y=>exact ⟨y,rfl⟩
   have key:=Equiv.removeNone_some _ hsome
   simp only [Equiv.trans_apply,finSuccEquiv'_symm_some] at key
   unfold del
   rw [←finSuccEquiv'_symm_some,key,Equiv.symm_apply_apply]
lemma Qq7 {n:ℕ} (a b:Fin (n+1)) (σ:Perm (Fin n)):del a b (ins a b σ)=σ:=by
 have:((finSuccEquiv' a).symm.trans ((ins a b σ).trans (finSuccEquiv' b))) =
  Equiv.optionCongr σ:=by
  ext1 x; simp [ins]
 unfold del
 rw [this,Equiv.removeNone_optionCongr]
def Qj7 {n:ℕ} (a b:Fin (n+1)) (P:Perm (Fin (n+1))→ Prop) (Q:Perm (Fin n)→ Prop)
    (hPQ:∀ σ,P (ins a b σ)↔Q σ) :
    {τ:Perm (Fin (n+1)) // τ a=b∧P τ} ≃ {σ:Perm (Fin n) // Q σ} where
 toFun τ:=⟨del a b τ.1,(hPQ _).1 (by rw [Qok a b τ.1 τ.2.1]; exact τ.2.2)⟩
 invFun σ:=⟨ins a b σ.1,Qg3 a b σ.1,(hPQ _).2 σ.2⟩
 left_inv τ:=Subtype.ext (Qok a b τ.1 τ.2.1)
 right_inv σ:=Subtype.ext (Qq7 a b σ.1)
open OMA.S_oeis_a022558
lemma Qfn {n k:ℕ} (a b:Fin (n+1)) (σ:Perm (Fin n)) (pat:Fin k→ ℕ)
 (h:AvoidsPattern (ins a b σ) pat):AvoidsPattern σ pat:=by
 rintro ⟨pos,hpos⟩
 apply h
 refine ⟨pos.trans (Fin.succAboveOrderEmb a),fun i j=>?_⟩
 show ins a b σ (a.succAbove (pos i))< ins a b σ (a.succAbove (pos j))↔_
 rw [Qbi,Qbi,Fin.succAbove_lt_succAbove_iff]
 exact hpos i j
lemma Qfo {n k:ℕ} (a b:Fin (n+1)) (σ:Perm (Fin n)) (pat:Fin k→ ℕ)
 (hσ:AvoidsPattern σ pat)
 (hno:∀ pos:Fin k ↪o Fin (n+1),
   (∀ i j,ins a b σ (pos i)< ins a b σ (pos j)↔pat i< pat j)→ ∀ i,pos i≠a) :
 AvoidsPattern (ins a b σ) pat:=by
 rintro ⟨pos,hpos⟩
 have hne:=hno pos hpos
 choose q hq using fun i=>Fin.exists_succAbove_eq (hne i)
 have hmono:StrictMono q:=by
  intro i j hij
  have:=pos.strictMono hij
  rw [←hq i,← hq j] at this
  exact Fin.succAbove_lt_succAbove_iff.1 this
 apply hσ
 refine ⟨OrderEmbedding.ofStrictMono q hmono,fun i j=>?_⟩
 have:=hpos i j
 rw [←hq i,← hq j,Qbi,Qbi,Fin.succAbove_lt_succAbove_iff] at this
 exact this
lemma Qoi {n k:ℕ} (τ:Perm (Fin (n+1))) (hτ:(τ (Fin.last n)).val≤ 1)
 (pat:Fin (k+1)→ ℕ) (j₁ j₂:Fin (k+1)) (hj:j₁≠j₂)
 (h₁:pat j₁< pat (Fin.last k)) (h₂:pat j₂< pat (Fin.last k))
 (pos:Fin (k+1) ↪o Fin (n+1)) (hpos:∀ i j,τ (pos i)< τ (pos j)↔pat i< pat j) :
 ∀ i,pos i≠Fin.last n:=by
 intro i hi
 have hil:i=Fin.last k:=by
  by_contra hne
  have:=pos.strictMono (Fin.lt_last_iff_ne_last.2 hne)
  rw [hi] at this
  exact (Fin.le_last _).not_gt this
 subst hil
 have a₁:=(hpos j₁ (Fin.last k)).2 h₁
 have a₂:=(hpos j₂ (Fin.last k)).2 h₂
 rw [hi,Fin.lt_def] at a₁ a₂
 have heq:τ (pos j₁)=τ (pos j₂):=Fin.ext (by omega)
 exact hj (pos.injective (τ.injective heq))
lemma Qm8 {n k:ℕ} (τ:Perm (Fin (n+1))) (hτ:τ 0=0)
 (pat:Fin (k+1)→ ℕ) (j:Fin (k+1)) (h:pat j< pat 0)
 (pos:Fin (k+1) ↪o Fin (n+1)) (hpos:∀ i j,τ (pos i)< τ (pos j)↔pat i< pat j) :
 ∀ i,pos i≠0:=by
 intro i hi
 have hi0:i=0:=by
  by_contra hne
  have:=pos.strictMono (Fin.pos_iff_ne_zero.2 hne)
  rw [hi] at this
  exact (Fin.zero_le _).not_gt this
 subst hi0
 have:=(hpos j 0).2 h
 rw [hi,hτ] at this
 exact (Fin.zero_le _).not_gt this
def C {n:ℕ} (p:Perm (Fin n)):Prop :=
 AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]
def Inc {n:ℕ} (w:ℕ) (p:Perm (Fin n)):Prop :=
 ∀ i j:Fin n,i< j→ j.val< w→ p i< p j
lemma Qlh {n:ℕ} (b:Fin (n+1)) (hb:b.val≤ 1) (σ:Perm (Fin n)) :
 C (ins (Fin.last n) b σ)↔C σ:=by
 have hl:(ins (Fin.last n) b σ (Fin.last n)).val≤ 1:=by rw [Qg3]; exact hb
 constructor
 · rintro ⟨h₁,h₂⟩
   exact ⟨Qfn _ _ _ _ h₁,Qfn _ _ _ _ h₂⟩
 · rintro ⟨h₁,h₂⟩
   exact ⟨Qfo _ _ _ _ h₁ fun pos hpos =>
    Qoi _ hl ![2,1,4,3] 0 1 (by decide) (by decide) (by decide) pos hpos,
    Qfo _ _ _ _ h₂ fun pos hpos =>
     Qoi _ hl ![4,1,5,2,6,3] 1 3 (by decide) (by decide) (by decide) pos hpos⟩
lemma Qpb {n:ℕ} (σ:Perm (Fin n)):C (ins 0 0 σ)↔C σ:=by
 have h0:ins 0 0 σ 0=0:=Qg3 _ _ _
 constructor
 · rintro ⟨h₁,h₂⟩
   exact ⟨Qfn _ _ _ _ h₁,Qfn _ _ _ _ h₂⟩
 · rintro ⟨h₁,h₂⟩
   exact ⟨Qfo _ _ _ _ h₁ fun pos hpos =>
    Qm8 _ h0 ![2,1,4,3] 1 (by decide) pos hpos,
    Qfo _ _ _ _ h₂ fun pos hpos =>
     Qm8 _ h0 ![4,1,5,2,6,3] 1 (by decide) pos hpos⟩
lemma Qi7 {n:ℕ} (b:Fin (n+1)) (σ:Perm (Fin n)) (w:ℕ) (hw:w≤ n) :
 Inc w (ins (Fin.last n) b σ)↔Inc w σ:=by
 constructor
 · intro h i j hij hjw
   have:=h i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij) (by simpa using hjw)
   rwa [←Fin.succAbove_last,Qbi,Qbi,
    Fin.succAbove_lt_succAbove_iff] at this
 · intro h i j hij hjw
   obtain ⟨j',rfl⟩:=Fin.exists_castSucc_eq.2 (Fin.ne_of_val_ne (by simp; omega) :
    j≠Fin.last n)
   obtain ⟨i',rfl⟩:=Fin.exists_castSucc_eq.2 (Fin.ne_of_val_ne (by
    simp [Fin.lt_def] at hij ⊢; omega):i≠Fin.last n)
   rw [←Fin.succAbove_last,Qbi,Qbi,Fin.succAbove_lt_succAbove_iff]
   exact h i' j' (Fin.castSucc_lt_castSucc_iff.1 hij) (by simpa using hjw)
lemma Qnc {n:ℕ} (σ:Perm (Fin n)) (w:ℕ) :
 Inc w (ins 0 0 σ)↔Inc (w-1) σ:=by
 constructor
 · intro h i j hij hjw
   have:=h i.succ j.succ (Fin.succ_lt_succ_iff.2 hij) (by simp; omega)
   rwa [←Fin.succAbove_zero,Qbi,Qbi,
    Fin.succAbove_lt_succAbove_iff] at this
 · intro h i j hij hjw
   obtain ⟨j',rfl⟩:=Fin.exists_succ_eq.2 (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
   induction i using Fin.cases with
   | zero =>
     rw [Qg3,← Fin.succAbove_zero,Qbi,Fin.succAbove_zero]
     exact Fin.succ_pos _
   | succ i' =>
     rw [←Fin.succAbove_zero,Qbi,Qbi,Fin.succAbove_lt_succAbove_iff]
     exact h i' j' (Fin.succ_lt_succ_iff.1 hij) (by simp at hjw; omega)
lemma Qo3 {α:Type} [Finite α] (P R:α→ Prop) :
 Nat.card {x // P x}=Nat.card {x // P x∧¬ R x}+Nat.card {x // P x∧R x}:=by
 classical
 rw [←Nat.card_congr (Equiv.sumCompl (fun y:{x // P x}=>R y.1)),Nat.card_sum,
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P R),
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x=>¬ R x)),add_comm]
lemma U0 (m w:ℕ) (hm:1≤ m) (N:ℕ) (hN:N=0+1+m) :
 Nat.card {p:Perm (Fin N) //
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
   (∀ i:Fin N,i.val=0+m→ (p i).val=0) ∧
   (∀ i j:Fin N,i< j→ (p i).val< 0→ (p j).val< 0→ p i< p j) ∧
   (0< 0→ ∀ i:Fin N,i.val=0→ (p i).val≠0) ∧
   w≤ N∧∀ i j:Fin N,i< j→ j.val< w→ p i< p j} =
  Nat.card {p:Perm (Fin m) //
   AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
    w≤ m∧∀ i j:Fin m,i< j→ j.val< w→ p i< p j}:=by
 obtain rfl:N=m+1:=by omega
 refine Nat.card_congr ((Equiv.subtypeEquivRight ?_).trans
  ((Qj7 (Fin.last m) 0 (fun τ=>C τ∧w≤ m+1∧Inc w τ)
    (fun σ=>C σ∧w≤ m∧Inc w σ) ?_).trans (Equiv.subtypeEquivRight ?_)))
 · intro p
   constructor
   · rintro ⟨h₁,h₂,hl,-,-,hw,hinc⟩
     exact ⟨Fin.ext (hl _ (by simp)),⟨h₁,h₂⟩,hw,hinc⟩
   · rintro ⟨hl,⟨h₁,h₂⟩,hw,hinc⟩
     refine ⟨h₁,h₂,fun i hi=>?_,fun i j _ h=>absurd h (Nat.not_lt_zero _),
      fun h=>absurd h (lt_irrefl 0),hw,hinc⟩
     have:i=Fin.last m:=Fin.ext (by simp; omega)
     rw [this,hl]; rfl
 · intro σ
   rw [Qlh _ (by simp) σ]
   by_cases hw:w≤ m
   · rw [Qi7 _ _ _ hw]
     exact ⟨fun h=>⟨h.1,hw,h.2.2⟩,fun h=>⟨h.1,by omega,h.2.2⟩⟩
   · constructor
     · rintro ⟨-,hw1,hinc⟩
       exfalso
       have:=hinc 0 (Fin.last m) (by simp [Fin.lt_def]; omega) (by simp; omega)
       rw [Qg3] at this
       exact Fin.not_lt_zero _ this
     · rintro ⟨-,hw',-⟩
       exact absurd hw' hw
 · intro σ
   exact ⟨fun h=>⟨h.1.1,h.1.2,h.2⟩,fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
lemma U1 (m w:ℕ) (N:ℕ) (hN:N=1+1+m) :
 Nat.card {p:Perm (Fin N) //
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
   (∀ i:Fin N,i.val=1+m→ (p i).val=1) ∧
   (∀ i j:Fin N,i< j→ (p i).val< 1→ (p j).val< 1→ p i< p j) ∧
   (0< 1→ ∀ i:Fin N,i.val=0→ (p i).val≠0) ∧
   w≤ N∧∀ i j:Fin N,i< j→ j.val< w→ p i< p j} =
  Nat.card {σ:Perm (Fin (m+1)) // (C σ∧w≤ m+1∧Inc w σ)∧¬ σ 0=0}:=by
 obtain rfl:N=m+1+1:=by omega
 refine Nat.card_congr ((Equiv.subtypeEquivRight ?_).trans
  ((Qj7 (Fin.last (m+1)) 1 (fun τ=>C τ∧τ 0≠0∧w≤ m+2∧Inc w τ)
    (fun σ=>(C σ∧w≤ m+1∧Inc w σ)∧¬ σ 0=0) ?_)))
 · intro p
   constructor
   · rintro ⟨h₁,h₂,hl,-,h0,hw,hinc⟩
     refine ⟨Fin.ext ?_,⟨h₁,h₂⟩,fun h=>h0 one_pos 0 rfl (by rw [h]; rfl),hw,hinc⟩
     rw [hl _ (by simp; omega)]; simp
   · rintro ⟨hl,⟨h₁,h₂⟩,h0,hw,hinc⟩
     refine ⟨h₁,h₂,fun i hi=>?_,fun i j hij hi hj=>?_,fun _ i hi=>?_,hw,hinc⟩
     · have:i=Fin.last (m+1):=Fin.ext (by simp; omega)
       rw [this,hl]; simp
     · exact absurd (p.injective (Fin.ext (by omega))) hij.ne
     · have:i=0:=Fin.ext hi
       rw [this]
       exact fun h=>h0 (Fin.ext h)
 · intro σ
   have hz:ins (Fin.last (m+1)) 1 σ 0=(1:Fin (m+2)).succAbove (σ 0):=by
    rw [←Qbi,Fin.succAbove_last]; rfl
   have hz':ins (Fin.last (m+1)) 1 σ 0≠0↔¬ σ 0=0:=by
    rw [hz,Ne,Fin.succAbove_eq_zero_iff (by simp)]
   rw [Qlh _ (by simp) σ,hz']
   by_cases hw:w≤ m+1
   · rw [Qi7 _ _ _ hw]
     exact ⟨fun h=>⟨⟨h.1,hw,h.2.2.2⟩,h.2.1⟩,fun h=>⟨h.1.1,h.2,by omega,h.1.2.2⟩⟩
   · constructor
     · rintro ⟨-,h0,hw1,hinc⟩
       exfalso
       have:=hinc 0 (Fin.last (m+1)) (by simp [Fin.lt_def])
        (by simp; omega)
       rw [Qg3] at this
       rw [←hz'] at h0
       exact h0 (Fin.ext (by rw [Fin.lt_def] at this; simp at this; omega))
     · rintro ⟨⟨-,hw',-⟩,-⟩
       exact absurd hw' hw
lemma U_zero (m w:ℕ) :
 Nat.card {σ:Perm (Fin (m+1)) // (C σ∧w≤ m+1∧Inc w σ)∧σ 0=0} =
  Nat.card {p:Perm (Fin m) //
   AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
    w-1≤ m∧∀ i j:Fin m,i< j→ j.val< w-1→ p i< p j}:=by
 refine Nat.card_congr ((Equiv.subtypeEquivRight fun σ=>and_comm).trans
  ((Qj7 0 0 (fun τ=>C τ∧w≤ m+1∧Inc w τ)
    (fun σ=>AvoidsPattern σ ![2,1,4,3]∧AvoidsPattern σ ![4,1,5,2,6,3] ∧
      w-1≤ m∧Inc (w-1) σ) ?_)))
 intro σ
 rw [Qpb,Qnc]
 exact ⟨fun h=>⟨h.1.1,h.1.2,by omega,h.2.2⟩,fun h=>⟨⟨h.1,h.2.1⟩,by omega,h.2.2.2⟩⟩
theorem solution :
 ∀ (h : ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ),
   (∀ n w:ℕ,h n w=(Nat.card {p:Equiv.Perm (Fin n) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        w≤ n∧∀ i j:Fin (n),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ l m w:ℕ,u l m w=(Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
        (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
        (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
        w≤ l+1+m∧∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ m w:ℕ,1≤ m→ u 0 m w=h m w∧u 1 m w=h (m+1) w-h m (w-1)):=by
 intro h u hh hu m w hm
 constructor
 · rw [hu,hh]
   exact_mod_cast U0 m w hm _ rfl
 · rw [hu, hh,hh,U1 m w _ rfl,← U_zero m w]
   have hs:=Qo3 (α:=Perm (Fin (m+1)))
    (fun σ=>C σ∧w≤ m+1∧Inc w σ) (fun σ=>σ 0=0)
   have he:Nat.card {p:Perm (Fin (m+1)) //
    AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
     w≤ m+1∧∀ i j:Fin (m+1),i< j→ j.val< w→ p i< p j} =
    Nat.card {σ:Perm (Fin (m+1)) // C σ∧w≤ m+1∧Inc w σ} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun σ=>by simp only [C,Inc,and_assoc])
   rw [he,hs]
   push_cast
   ring
end A022558H2
theorem Qld:OMA.R_oeis_a022558_R1_H2_R1.H2:=A022558H2.solution
end
section
namespace A022558
private abbrev PS:=PowerSeries ℚ
private abbrev Qdk:=PowerSeries (Polynomial ℚ)
open PowerSeries
private theorem Qis (T F:PS) (hT:T=1+2*X*T^2)
 (hF:F*(T+1)^3=8*T^2) (hT₀:constantCoeff T=1) :
 (1-7*X-8*X^2)*derivative ℚ F=(-15+12*X)*F+16:=by
 let d:=derivative ℚ
 have ht':d T*(2-T)=2*T^3:=by
  have htD:=congrArg d hT
  have dc:derivative ℚ (2:PS)=0:=(derivative ℚ).map_natCast 2
  simp [d,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,dc] at htD
  have heq:2*X*T^2=T-1:=by linear_combination -hT
  linear_combination T*htD+2*d T*heq
 have hf':d F*(T+1)^4=16*T^4:=by
  have hfD:=congrArg d hF
  have dc:derivative ℚ (8:PS)=0:=(derivative ℚ).map_natCast 8
  simp [d,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,dc] at hfD
  linear_combination (T+1)*hfD-3*d T*hF+8*T*ht'
 have hc : (1-7*X-8*X^2)*(16*T^4) -
  ((-15+12*X)*(8*T^2)*(T+1)+16*(T+1)^4)=0:=by
  have ht:2*X*T^2=T-1:=by linear_combination -hT
  calc
   _ = 16*T^4-56*T^2*(2*X*T^2)-32*(2*X*T^2)^2
       + 120*T^2*(T+1)-48*(2*X*T^2)*(T+1) -
       16*(T+1)^4:=by ring
   _=0:=by rw [ht]; ring
 have hn:(T+1)^4≠0:=by
  apply pow_ne_zero
  intro h
  have h0:=congrArg (constantCoeff (R:=ℚ)) h
  simp [hT₀] at h0
 apply mul_right_cancel₀ hn
 change (1-7*X-8*X^2)*d F*(T+1)^4=_
 linear_combination hc+(1-7*X-8*X^2)*hf' -
  (-15+12*X)*(T+1)*hF
noncomputable def T:PS:=rescale (2:ℚ) (PowerSeries.map (Nat.castRingHom ℚ) catalanSeries)
theorem T_zero:constantCoeff T=1:=by
 simp [T,← coeff_zero_eq_constantCoeff_apply,coeff_rescale]
theorem T_eq:T=1+2*X*T^2:=by
 let φ:=(rescale (2:ℚ)).comp (PowerSeries.map (Nat.castRingHom ℚ))
 have h:=congrArg φ catalanSeries_sq_mul_X_add_one
 have rescaleX:rescale (2:ℚ) X=2*X:=by rw [rescale_X,map_ofNat]
 simp only [φ,RingHom.comp_apply,map_add,map_mul,map_pow,map_one,
  map_X,rescaleX] at h
 change T^2*(2*X)+1=T at h
 linear_combination -h
theorem Qio (Y DY F:PS)
 (hy₀:constantCoeff Y=1) (hdy₀:constantCoeff DY=0) (hf₀:constantCoeff F=1)
 (hquad:(1-X*T)*Y*((T+1)*F-Y)=T*F)
 (hdiff:-X*Y*((T+1)*F-Y)+(1-X*T)*(DY*((T+1)*F-2*Y)+Y*F)=F) :
 F*(T+1)^3=8*T^2:=by
 let E:PS:=1-X*T
 let V:PS:=T+1
 have he:2*T*E=V:=by dsimp [E,V]; linear_combination T_eq
 have product:E^2*(V*DY-Y)*(V*F-2*Y)=0:=by
  change E*Y*(V*F-Y)=T*F at hquad
  change -X*Y*(V*F-Y)+E*(DY*(V*F-2*Y)+Y*F)=F at hdiff
  have he':2*T*E=V:=he
  dsimp [E,V] at hquad hdiff he' ⊢
  linear_combination (T+1)*(1-X*T)*hdiff +
   (X*(T+1)-2*(1-X*T))*hquad-F*he'
 have hnE:E^2≠0:=by
  apply pow_ne_zero
  intro he0
  have h:=congrArg (constantCoeff (R:=ℚ)) he0
  simp [E] at h
 have hnD:V*DY-Y≠0:=by
  intro h0
  have h:=congrArg (constantCoeff (R:=ℚ)) h0
  simp [hdy₀,hy₀] at h
 have hcrit:V*F-2*Y=0:=(mul_eq_zero.mp product).resolve_left (mul_ne_zero hnE hnD)
 have hnF:F≠0:=by
  intro h0
  have h:=congrArg (constantCoeff (R:=ℚ)) h0
  simp [hf₀] at h
 have q:E*V^2*F=4*T:=by
  apply mul_right_cancel₀ hnF
  linear_combination 4*hquad+E*(V*F-2*Y)*hcrit
 change F*V^3=8*T^2
 linear_combination 2*T*q-V^2*F*he
theorem Qh9 (a:ℕ→ ℤ) (T:PS)
 (hT:T=1+2*X*T^2) (hT₀:constantCoeff T=1)
 (hF:(PowerSeries.mk fun n=>(a n:ℚ))*(T+1)^3=8*T^2) (k:ℕ) :
 ((k:ℤ)+4)*a (k+4)=(7*k+6)*a (k+3)+(8*k+28)*a (k+2):=by
 let F:PS:=PowerSeries.mk fun n=>(a n:ℚ)
 let d:=derivative ℚ F
 have heq:d-C 7*(X*d)-C 8*(X^2*d)=C (-15)*F+C 12*(X*F)+C 16:=by
  simpa only [map_ofNat,map_neg,sub_mul,add_mul,one_mul,mul_assoc] using
   Qis T F hT hF hT₀
 have h7:coeff (k+3) (X*d)=coeff (k+2) d:=coeff_succ_X_mul (k+2) d
 have h8:coeff (k+3) (X^2*d)=coeff (k+1) d:=coeff_X_pow_mul d 2 (k+1)
 have h12:coeff (k+3) (X*F)=coeff (k+2) F:=coeff_succ_X_mul (k+2) F
 have h:=congrArg (coeff (R:=ℚ) (k+3)) heq
 simp only [map_add,map_sub,coeff_C_mul,h7,h8,h12,
  coeff_C_of_ne_zero (a:=(16:ℚ)) (by omega:k+3≠0),add_zero,
  d,coeff_derivative,F,coeff_mk,Nat.cast_add,Nat.cast_ofNat] at h
 have hq:((k:ℚ)+4)*(a (k+4):ℚ) =
  (7*k+6)*(a (k+3):ℚ)+(8*k+28)*(a (k+2):ℚ):=by
  linear_combination h
 exact_mod_cast hq
end A022558
namespace A022558
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology
open PowerSeries
noncomputable def Q7 (a:PS):Qdk →+* PS:=by
 letI:UniformSpace ℚ:=⊥
 haveI:DiscreteTopology ℚ:=discreteTopology_bot ℚ
 letI:UniformSpace (Polynomial ℚ):=⊥
 haveI:DiscreteTopology (Polynomial ℚ):=discreteTopology_bot (Polynomial ℚ)
 exact eval₂Hom (φ:=Polynomial.eval₂RingHom C a) continuous_of_discreteTopology HasEval.X
@[simp] theorem Qfe (a:PS):Q7 a (X:Qdk)=X:=by
  letI:UniformSpace ℚ:=⊥
  haveI:DiscreteTopology ℚ:=discreteTopology_bot ℚ
  letI:UniformSpace (Polynomial ℚ):=⊥
  haveI:DiscreteTopology (Polynomial ℚ):=discreteTopology_bot (Polynomial ℚ)
  rw [Q7,coe_eval₂Hom,eval₂_X]
@[simp] theorem Qhe (a:PS) (z:Polynomial ℚ) :
   Q7 a (C z:Qdk)=z.eval₂ C a:=by
  letI:UniformSpace ℚ:=⊥
  haveI:DiscreteTopology ℚ:=discreteTopology_bot ℚ
  letI:UniformSpace (Polynomial ℚ):=⊥
  haveI:DiscreteTopology (Polynomial ℚ):=discreteTopology_bot (Polynomial ℚ)
  rw [Q7,coe_eval₂Hom,eval₂_C]
  rfl
theorem Qet (a:PS) (f:Qdk) :
 constantCoeff (Q7 a f)=(constantCoeff f).eval (constantCoeff a):=by
 letI:UniformSpace ℚ:=⊥
 haveI:DiscreteTopology ℚ:=discreteTopology_bot ℚ
 letI:UniformSpace (Polynomial ℚ):=⊥
 haveI:DiscreteTopology (Polynomial ℚ):=discreteTopology_bot (Polynomial ℚ)
 let ψ:=Polynomial.eval₂RingHom (C (R:=ℚ)) a
 have hψ:Continuous ψ:=continuous_of_discreteTopology
 have hx:HasEval (X:PS):=HasEval.X
 have hcc:Continuous (constantCoeff (R:=ℚ)):=WithPiTopology.continuous_constantCoeff ℚ
 have h:=congrFun (comp_eval₂ hψ hx hcc) f
 rw [Function.comp_apply,constantCoeff_X] at h
 change constantCoeff (Q7 a f)=_
 have hc:Continuous ((constantCoeff (R:=ℚ)).comp ψ):=hcc.comp hψ
 rw [Q7,coe_eval₂Hom,h,eval₂_eq_tsum hc HasEval.zero]
 rw [tsum_eq_single 0]
 · simp [ψ,Polynomial.coe_eval₂RingHom,Polynomial.hom_eval₂,Polynomial.eval₂_id,constantCoeff_comp_C]
 · intro n hn
   simp [zero_pow hn]
theorem Qev (a:PS) (f:PS):Q7 a (PowerSeries.map Polynomial.C f)=f:=by
 letI:UniformSpace ℚ:=⊥
 haveI:DiscreteTopology ℚ:=discreteTopology_bot ℚ
 letI:UniformSpace (Polynomial ℚ):=⊥
 haveI:DiscreteTopology (Polynomial ℚ):=discreteTopology_bot (Polynomial ℚ)
 let ψ:=Polynomial.eval₂RingHom (C (R:=ℚ)) a
 have hψ:Continuous ψ:=continuous_of_discreteTopology
 have hx:HasEval (X:PS):=HasEval.X
 rw [Q7,coe_eval₂Hom]
 apply (hasSum_eval₂ hψ hx _).unique
 have hterm (n:ℕ):C (coeff n f)*X^n=monomial n (coeff n f):=by
  apply PowerSeries.ext
  intro j
  simp only [coeff_C_mul,coeff_X_pow,coeff_monomial]
  split_ifs<;> simp
 simpa [ψ,Polynomial.coe_eval₂RingHom,coeff_map,Polynomial.eval₂_C,hterm]
  using hasSum_of_monomials_self f
noncomputable def Q2 (f:Qdk):Qdk :=
 PowerSeries.mk fun n=>Polynomial.derivative (coeff n f)
@[simp] theorem Qlr (f g:Qdk):Q2 (f+g)=Q2 f+Q2 g:=by
  apply PowerSeries.ext
  intro n
  simp [Q2]
@[simp] theorem Qln (f g:Qdk):Q2 (f-g)=Q2 f-Q2 g:=by
  apply PowerSeries.ext
  intro n
  simp [Q2]
@[simp] theorem Qlp (f g:Qdk):Q2 (f*g)=Q2 f*g+f*Q2 g:=by
  apply PowerSeries.ext
  intro n
  simp [Q2,coeff_mul,Polynomial.derivative_mul,Finset.sum_add_distrib,add_comm]
@[simp] theorem Qm5:Q2 (X:Qdk)=0:=by
  apply PowerSeries.ext
  intro n
  simp only [Q2,coeff_mk,coeff_X,map_zero]
  split_ifs<;> simp
@[simp] theorem Qlo:Q2 (1:Qdk)=0:=by
  apply PowerSeries.ext
  intro n
  simp only [Q2,coeff_mk,coeff_one,map_zero]
  split_ifs<;> simp
@[simp] theorem Qic:Q2 (C (Polynomial.X:Polynomial ℚ))=1:=by
  apply PowerSeries.ext
  intro n
  simp only [Q2,coeff_mk,coeff_C,coeff_one]
  split_ifs<;> simp
@[simp] theorem Qlq (f:PS):Q2 (PowerSeries.map Polynomial.C f)=0:=by
  apply PowerSeries.ext
  intro n
  simp [Q2,coeff_map]
end A022558
namespace A022558
variable {R:Type*} [CommRing R] [IsDomain R]
theorem Qlk {x f r s:R} (hx:x≠0) (hf:f-1≠0) (hr:r≠0)
 (hr_def:(1-x)*f-1=x*r*(f-1))
 (h:-r*(f-1-x*f^2)=((1-x)*f-1)*(f-s)):s=r:=by
 apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx hr) hf)
 linear_combination h+(r+f-s)*hr_def
theorem Qir {x y f h r:R} (ha:1-x*(r+1)≠0)
 (hr:(1-x)*f-1=x*r*(f-1))
 (hs:(y-r)*((1-x*y)*(h-1-x*h^2)-x*y) =
   (1-x*y)*((1-x-x*y)*h-1)*(h-r)) :
 (1-x*y)*h*((y+1)*f-h)=y*f:=by
 have he:(1-x*(r+1))*f=1-x*r:=by linear_combination hr
 apply mul_left_cancel₀ ha
 linear_combination hs+((1-x*y)*(y+1)*h-y)*he
def Qby (a:R):ℕ→ R
 | 0=>1
 | l+1=>1+a*Qby a l
theorem Qkg {t r a:R} {u q:ℕ→ R}
 (hu:∀ l,u (l+1)-u 1=r*(u l-u 0))
 (hq₀:q 0=u 0)
 (hq:∀ l,q (l+1)=u (l+1)+t*q l+a*Qby r l) (l:ℕ) :
 (t - r)*q l=(t-r)*u 0*Qby t l +
   (u 1-u 0+a)*(Qby t l-Qby r l):=by
 have hcolumn (j:ℕ):u (j+1)=u 0+(u 1-u 0)*Qby r j:=by
  induction j with
  | zero=>simp [Qby]
  | succ j ih =>
     simp only [Qby]
     linear_combination hu (j+1)+r*ih
 induction l with
 | zero=>simp [Qby,hq₀]
 | succ l ih =>
    rw [hq,hcolumn]
    simp only [Qby]
    linear_combination t*ih
end A022558
namespace A022558
open PowerSeries Finset
def tail (h:ℕ→ ℕ→ ℤ):PS:=PowerSeries.mk fun n=>(h (n+1) 0:ℚ)
def Qcg (h:ℕ→ ℕ→ ℤ):PS:=PowerSeries.mk fun n=>(h (n+2) 0:ℚ)-h (n+1) 0
def Q6 (u:ℕ→ ℕ→ ℕ→ ℤ) (l w:ℕ):PS :=
 PowerSeries.mk fun n=>(u l (n+1) w:ℚ)
theorem Qo1 (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ)
 (he : ∀ l m w:ℕ,
   ∑ j∈range m,h (j+1) 0*(u (l+1) (m-j) w-u 1 (m-j) w) =
     ∑ j∈range m,(h (j+2) 0-h (j+1) 0)*(u l (m-j) w-u 0 (m-j) w))
 (l w:ℕ) :
 tail h*(Q6 u (l+1) w-Q6 u 1 w) =
  Qcg h*(Q6 u l w-Q6 u 0 w):=by
 apply PowerSeries.ext
 intro n
 simp only [coeff_mul,map_sub,tail,Qcg,Q6,coeff_mk]
 rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 have main:=congrArg (Int.castRingHom ℚ) (he l (n+1) w)
 simp only [map_sum,map_sub,map_mul] at main
 convert main using 1<;> refine sum_congr rfl fun j hj=>?_ <;>
  rw [show n-j+1=n+1-j by have:=mem_range.mp hj; omega]<;> rfl
theorem Qmu (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ) (r:PS)
 (ha:tail h≠0) (hr:Qcg h=tail h*r)
 (hm:∀ l w:ℕ,
   tail h*(Q6 u (l+1) w-Q6 u 1 w)=Qcg h*(Q6 u l w-Q6 u 0 w))
 (l w:ℕ):Q6 u (l+1) w-Q6 u 1 w=r*(Q6 u l w-Q6 u 0 w):=by
 exact mul_left_cancel₀ ha (by simpa only [hr,mul_assoc] using hm l w)
theorem Qn9 (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ) (r:PS)
 (hr:Qcg h=tail h*r)
 (hlin:∀ l w:ℕ,Q6 u (l+1) w-Q6 u 1 w=r*(Q6 u l w-Q6 u 0 w))
 (hinit:∀ m w:ℕ,1≤ m→ u 0 m w=h m w∧u 1 m w=h (m+1) w-h m (w-1))
 (l:ℕ):Q6 u l 0=tail h*r^l:=by
 have h0:Q6 u 0 0=tail h:=by
  ext n
  simp [Q6,tail,(hinit (n+1) 0 (by omega)).1]
 have h1:Q6 u 1 0=Qcg h:=by
  ext n
  simp [Q6,Qcg,(hinit (n+1) 0 (by omega)).2]
 induction l with
 | zero=>simpa using h0
 | succ l ih =>
    have hl:=hlin l 0
    rw [h0,h1,hr,ih] at hl
    rw [pow_succ]
    linear_combination hl
end A022558
namespace A022558
open Finset PowerSeries
def Qcd (h:ℕ→ ℕ→ ℤ):PS:=PowerSeries.mk fun n=>(h n 0:ℚ)
noncomputable def ratio (h:ℕ→ ℕ→ ℤ):PS:=(tail h)⁻¹*Qcg h
theorem Qif
 (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ)
 (h0:h 0 0=1) (hzero:∀ n w:ℕ,n< w→ h n w=0)
 (hrec : ∀ n w:ℕ,h (n+1) w=(if w=n+1 then 1 else h n w) +
   ∑ k∈range n,∑ l∈range (k+1),(h k l-h k (l+1)) *
     ∑ j∈range (l+1),u (l-j) (n-k) (w-j))
 (hinit:∀ m w:ℕ,1≤ m→ u 0 m w=h m w∧u 1 m w=h (m+1) w-h m (w-1)) :
 (∀ w,h 1 w=h 0 (w-1))∧h 2 0=2:=by
 have h10:h 1 0=1:=by simpa [h0] using hrec 0 0
 have h01:h 0 1=0:=hzero 0 1 (by decide)
 have hu:u 0 1 0=1:=(hinit 1 0 (by decide)).1.trans h10
 refine ⟨?_,?_⟩
 · intro w
   have hw:=hrec 0 w
   simp only [sum_range_zero,add_zero] at hw
   cases w with
   | zero=>simp [h10,h0]
   | succ w =>
     cases w with
     | zero=>simpa [h0] using hw
     | succ w=>simpa [hzero 0 (w+2) (by omega),hzero 0 (w+1) (by omega)] using hw
 · simpa [h10,h0,h01,hu] using hrec 1 0
theorem Qj9 (h:ℕ→ ℕ→ ℤ) (h0:h 0 0=1) (h1:h 1 0=1) (h2:h 2 0=2) :
 constantCoeff (ratio h)=1∧Qcg h=tail h*ratio h ∧
  (1-X)*Qcd h-1=X*ratio h*(Qcd h-1):=by
 have hA:constantCoeff (tail h)=1:=by simp [tail,h1]
 have hB:constantCoeff (Qcg h)=1:=by norm_num [Qcg,h2,h1]
 have hr:Qcg h=tail h*ratio h:=by
  simp only [ratio,← mul_assoc,PowerSeries.mul_inv_cancel (tail h) (by simp [hA]),one_mul]
 refine ⟨by simp [ratio,hA,hB],hr,?_⟩
 have hF:Qcd h-1=X*tail h:=by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>simp [Qcd,h0]
  | succ n=>simp [Qcd,tail,Nat.succ_ne_zero]
 have hAB:tail h=1+X*(tail h+Qcg h):=by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>simp [tail,h1]
  | succ n=>simp [tail,Qcg,Nat.succ_ne_zero,Nat.succ_eq_add_one,Nat.add_assoc]
 linear_combination (1-X-X*ratio h)*hF+X*hAB+X^2*hr
end A022558
namespace A022558
open Finset PowerSeries
noncomputable def rows (h:ℕ→ ℕ→ ℤ):Qdk:=PowerSeries.mk fun n =>
 ∑ j∈range (n+1),Polynomial.monomial j (h n j:ℚ)
theorem Qdo (h:ℕ→ ℕ→ ℤ) (hzero:∀ n w:ℕ,n< w→ h n w=0) (n w:ℕ) :
 ((coeff n (rows h)).coeff w)=(h n w:ℚ):=by
 classical
 simp only [rows,coeff_mk,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
 by_cases hw:w∈range (n+1)
 · rw [sum_eq_single_of_mem w hw]
   · simp
   · intro j _ hj
     simp [hj]
 · have hz:h n w=0:=hzero n w (by simpa [mem_range] using hw)
   rw [hz,Int.cast_zero]
   refine sum_eq_zero fun j hj=>if_neg ?_
   intro eq
   exact hw (eq ▸ hj)
theorem Qfx (h:ℕ→ ℕ→ ℤ) (h0:h 0 0=1)
 (hzero:∀ n w:ℕ,n< w→ h n w=0):constantCoeff (rows h)=1:=by
 apply Polynomial.ext
 intro w
 rw [←coeff_zero_eq_constantCoeff_apply,Qdo h hzero,Polynomial.coeff_one]
 cases w with
 | zero=>simp [h0]
 | succ w=>simp [hzero _ _ (Nat.zero_lt_succ w)]
noncomputable def extract (w:ℕ):Qdk →+ PS where
 toFun f:=PowerSeries.mk fun n=>((coeff n f).coeff w)
 map_zero':=by
  apply PowerSeries.ext
  intro n
  simp
 map_add' _ _:=by
  apply PowerSeries.ext
  intro n
  simp
@[simp] theorem Qdn (w n:ℕ) (f:Qdk) :
   coeff n (extract w f)=(coeff n f).coeff w:=by simp [extract]
@[simp] theorem Qhh (w:ℕ) (f:PS) (g:Qdk) :
   extract w (PowerSeries.map Polynomial.C f*g)=f*extract w g:=by
  apply PowerSeries.ext
  intro n
  simp only [coeff_mul,Qdn,coeff_map,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
@[simp] theorem Qhm (g:Qdk) :
   extract 0 (C (Polynomial.X:Polynomial ℚ)*g)=0:=by
  apply PowerSeries.ext
  intro n
  simp
@[simp] theorem Qhn (w:ℕ) (g:Qdk) :
   extract (w+1) (C (Polynomial.X:Polynomial ℚ)*g)=extract w g:=by
  apply PowerSeries.ext
  intro n
  simp [Polynomial.coeff_X_mul]
end A022558
namespace A022558
open PowerSeries
noncomputable abbrev Qt:PS →+* Qdk:=PowerSeries.map Polynomial.C
noncomputable abbrev Qbd:Qdk:=C (Polynomial.X:Polynomial ℚ)
noncomputable def unshift (H:Qdk):Qdk :=
 PowerSeries.mk fun n=>coeff (n+1) H
noncomputable def Qbe (h:ℕ→ ℕ→ ℤ):Qdk:=rows h-1
noncomputable def Qdd (h:ℕ→ ℕ→ ℤ):Qdk :=
 unshift (Qbe h)-(Qbd*rows h+Qt (Qcd h))
noncomputable def Q1 (h:ℕ→ ℕ→ ℤ):ℕ→ Qdk
 | 0=>Qbe h
 | l+1=>Qdd h+Qt (ratio h)*(Q1 h l-Qbe h)
@[simp] theorem Qja (w:ℕ) (f:PS):extract w (Qt f)=if w=0 then f else 0:=by
  apply PowerSeries.ext
  intro n
  simp only [Qdn,coeff_map,Polynomial.coeff_C]
  split_ifs<;> simp
@[simp] theorem Qj0 (w:ℕ):extract w (1:Qdk)=if w=0 then 1 else 0:=by
  rw [←map_one Qt,Qja]
theorem Qg5 (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ)
 (h0:h 0 0=1) (hzero:∀ n w,n< w→ h n w=0) (h1:∀ w,h 1 w=h 0 (w-1))
 (hinit:∀ m w:ℕ,1≤ m→ u 0 m w=h m w∧u 1 m w=h (m+1) w-h m (w-1))
 (hlin:∀ l w:ℕ,Q6 u (l+1) w-Q6 u 1 w=ratio h*(Q6 u l w-Q6 u 0 w))
 (l w:ℕ):extract w (Q1 h l)=X*Q6 u l w:=by
 have hu0:extract w (Qbe h)=X*Q6 u 0 w:=by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [Qbe,map_sub,Qdn,Qdo h hzero,Qj0,coeff_zero_X_mul]
    cases w with
    | zero=>simp [h0]
    | succ w=>simp [hzero 0 (w+1) (by omega)]
  | succ n =>
    simp only [Qbe,map_sub,Qdn,Qdo h hzero,Qj0,
     coeff_succ_X_mul,Q6,coeff_mk]
    split_ifs with hw<;> simp [coeff_one,(hinit (n+1) w (by omega)).1]
 have prev (n:ℕ):coeff n (extract w (Qbd*rows h+Qt (Qcd h))) =
  (h n (w-1):ℚ):=by
  rw [map_add]
  cases w with
  | zero=>simp [Qcd]
  | succ w=>simp [Qdo h hzero]
 have us (n:ℕ):coeff n (extract w (unshift (Qbe h)))=(h (n+1) w:ℚ):=by
  simp [Qdn,unshift,Qbe,coeff_one,Qdo h hzero]
 have hu1:extract w (Qdd h)=X*Q6 u 1 w:=by
  apply PowerSeries.ext
  intro n
  simp only [Qdd,map_sub,us,prev]
  cases n with
  | zero=>simp [h1]
  | succ n=>simp [Q6,(hinit (n+1) w (by omega)).2]
 induction l with
 | zero=>exact hu0
 | succ l ih =>
    simp only [Q1,map_add,Qhh,map_sub,hu0,hu1,ih]
    linear_combination -X*(hlin l w)
theorem Qkh (h:ℕ→ ℕ→ ℤ) (h0:h 0 0=1)
 (hzero:∀ n w:ℕ,n< w→ h n w=0) :
 X * (Qdd h-Qbe h+Qt (Qcd h-1)) =
   (1-X-X*Qbd)*rows h-1:=by
 have hs:X*unshift (Qbe h)=Qbe h:=by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>simp [Qbe,coeff_zero_eq_constantCoeff_apply,Qfx h h0 hzero]
  | succ n=>simp [unshift]
 simp only [Qdd,mul_add,mul_sub,map_sub,map_one]
 rw [hs]
 dsimp [Qbe]
 ring
end A022558
namespace A022558
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology
def Qbp {R:Type*} [Semiring R] (f:ℕ→ PowerSeries R):Prop :=
 ∀ n l,n< l→ coeff n (f l)=0
noncomputable def collect {R:Type*} [Semiring R] (f:ℕ→ PowerSeries R):PowerSeries R :=
 PowerSeries.mk fun n=>∑ l∈range (n+1),coeff n (f l)
@[simp] theorem Qgi {R:Type*} [Semiring R] (f:ℕ→ PowerSeries R) (n:ℕ) :
   coeff n (collect f) =∑l∈range (n+1),coeff n (f l):=coeff_mk n _
theorem Qhz {R:Type*} [Semiring R] [TopologicalSpace R]
 {f:ℕ→ PowerSeries R} (hf:Qbp f):HasSum f (collect f):=by
 apply (WithPiTopology.hasSum_iff_hasSum_coeff (R:=R)).mpr
 intro n
 rw [Qgi]
 refine hasSum_sum_of_ne_finset_zero (fun l hl=>hf n l ?_)
 have h:¬l< n+1:=fun h=>hl (mem_range.mpr h)
 omega
theorem support_mul {R:Type*} [Semiring R] {f:ℕ→ PowerSeries R}
 (hf:Qbp f) (g:ℕ→ PowerSeries R):Qbp (fun l=>f l*g l):=by
 intro n l h
 rw [coeff_mul]
 refine sum_eq_zero fun ij hij=>?_
 have he:ij.1+ij.2=n:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
 rw [hf ij.1 l (by omega),zero_mul]
theorem Qin {R:Type*} [CommSemiring R] {f:ℕ→ PowerSeries R}
 (hf:Qbp f) (g:PowerSeries R):Qbp (fun l=>g*f l):=by
 simpa only [mul_comm] using support_mul hf (fun _=>g)
theorem Qhq {R:Type*} [CommSemiring R] [TopologicalSpace R] [T2Space R]
 [IsTopologicalSemiring R] {f:ℕ→ PowerSeries R} (hf:Qbp f) (g:PowerSeries R) :
 collect (fun l=>g*f l)=g*collect f :=
 (Qhz (Qin hf g)).unique ((Qhz hf).mul_left g)
theorem Qoc {R:Type*} [Semiring R] (f g:ℕ→ PowerSeries R) :
 collect (fun l=>f l+g l)=collect f+collect g:=by
 apply PowerSeries.ext
 intro n
 simp [sum_add_distrib]
theorem Qoa {R:Type*} [Ring R] (f g:ℕ→ PowerSeries R) :
 collect (fun l=>f l-g l)=collect f-collect g:=by
 apply PowerSeries.ext
 intro n
 simp [sum_sub_distrib]
theorem Qob {R S:Type*} [Semiring R] [Semiring S] (φ:R →+* S)
 (f:ℕ→ PowerSeries R):collect (fun l=>PowerSeries.map φ (f l))=PowerSeries.map φ (collect f):=by
 apply PowerSeries.ext
 intro n
 simp [coeff_map]
def Qcn (h:ℕ→ ℕ→ ℤ) (l:ℕ):PS :=
 PowerSeries.mk fun n=>(h n l:ℚ)-(h n (l+1):ℚ)
theorem Qip (h:ℕ→ ℕ→ ℤ) (hzero:∀ n w,n< w→ h n w=0) :
 Qbp (Qcn h):=by
 intro n l hl
 simp [Qcn,hzero n l hl,hzero n (l+1) (by omega)]
theorem Qha (h:ℕ→ ℕ→ ℤ) (hzero:∀ n w,n< w→ h n w=0) :
 Qbp (fun l=>Qt (Qcn h l)):=by
 intro n l hl
 rw [coeff_map,Qip h hzero n l hl,map_zero]
private theorem Qox (l w:ℕ):(Qby (Polynomial.X:Polynomial ℚ) l).coeff w =
 if w≤ l then 1 else 0:=by
 induction l generalizing w with
 | zero=>cases w<;> simp [Qby,Polynomial.coeff_one]
 | succ l ih =>
   cases w with
   | zero=>simp [Qby]
   | succ w=>simp [Qby,Polynomial.coeff_X_mul,Polynomial.coeff_one,ih]
theorem Qlz (l:ℕ):Qby Qbd l=C (Qby (Polynomial.X:Polynomial ℚ) l):=by
 induction l with
 | zero=>simp [Qby]
 | succ l ih=>simp [Qby,ih]
private theorem tail_sum (a:ℕ→ ℚ) (n w:ℕ) :
 ∑ l∈range (n+1),(if w≤ l then a l-a (l+1) else 0) =
   if w≤ n then a w-a (n+1) else 0:=by
 induction n with
 | zero =>
   cases w<;> simp
 | succ n ih =>
   rw [sum_range_succ,ih]
   by_cases hw:w≤ n
   · have hw':w≤ n+1:=by omega
     simp [hw,hw']
   · by_cases hw':w≤ n+1
     · have e:w=n+1:=by omega
       simp [hw,hw',e]
     · simp [hw,hw']
theorem Qhr (h:ℕ→ ℕ→ ℤ) (hzero:∀ n w,n< w→ h n w=0) :
 collect (fun l=>Qt (Qcn h l)*Qby Qbd l)=rows h:=by
 apply PowerSeries.ext
 intro n
 apply Polynomial.ext
 intro w
 simp only [Qgi,Qdo h hzero,Polynomial.finsetSum_coeff,Qlz,
  coeff_mul_C,coeff_map,Qcn,coeff_mk,Polynomial.coeff_C_mul,Qox]
 simp_rw [mul_ite,mul_one,mul_zero]
 rw [tail_sum]
 have hend:h n (n+1)=0:=hzero n (n+1) (by omega)
 split_ifs with hw
 · simp [hend]
 · simp [hzero n w (by omega:n< w)]
end A022558
namespace A022558
open Finset PowerSeries
noncomputable def Qbc (h:ℕ→ ℕ→ ℤ):ℕ→ Qdk
 | 0=>Qbe h
 | l + 1=>Q1 h (l+1)+Qbd*Qbc h l +
     Qt (Qcd h-1)*Qby (Qt (ratio h)) l
theorem Qme (r:PS) (l:ℕ):Qby (Qt r) l=Qt (Qby r l):=by
 induction l with
 | zero=>simp [Qby]
 | succ l ih=>simp [Qby,ih]
theorem geom_sum {R:Type*} [CommRing R] (r:R) (l:ℕ) :
 Qby r l =∑j∈range (l+1),r^j:=by
 induction l with
 | zero=>simp [Qby]
 | succ l ih =>
    rw [Qby,ih,sum_range_succ' (fun j=>r^j) (l+1),pow_zero,add_comm 1]
    simp_rw [pow_succ',← mul_sum]
theorem Qmy (h:ℕ→ ℕ→ ℤ) (h0:h 0 0=1):Qcd h-1=X*tail h:=by
 apply PowerSeries.ext
 intro n
 cases n with
 | zero=>simp [Qcd,h0]
 | succ n=>simp [Qcd,tail,Nat.succ_ne_zero]
theorem Qlm (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ)
 (h0:h 0 0=1) (hzero:∀ n w,n< w→ h n w=0) (h1:∀ w,h 1 w=h 0 (w-1))
 (hinit:∀ m w:ℕ,1≤ m→ u 0 m w=h m w∧u 1 m w=h (m+1) w-h m (w-1))
 (hr:Qcg h=tail h*ratio h)
 (hlin:∀ l w:ℕ,Q6 u (l+1) w-Q6 u 1 w=ratio h*(Q6 u l w-Q6 u 0 w))
 (l w:ℕ):extract w (Qbc h l) =∑j∈range (l+1),X*Q6 u (l-j) (w-j):=by
 have col:=Qg5 h u h0 hzero h1 hinit hlin
 have lower (l:ℕ):(Qcd h-1)*Qby (ratio h) l =∑j∈range (l+1),X*Q6 u (l-j) 0:=by
  rw [Qmy h h0,geom_sum,mul_sum]
  simp_rw [Qn9 h u (ratio h) hr hlin hinit,← mul_assoc]
  rw [←sum_range_reflect (fun j=>X*tail h*ratio h^j) (l+1)]
  apply sum_congr rfl
  intro j hj
  have e:l+1-1-j=l-j:=by omega
  rw [e]
 induction l generalizing w with
 | zero=>simpa [Qbc,Q1] using col 0 w
 | succ l ih =>
   rw [Qbc,map_add,map_add,col,Qme,← map_mul,Qja,sum_range_succ']
   cases w with
   | zero =>
     simp only [Qhm,if_true,add_zero,Nat.sub_zero,Nat.zero_sub,lower,
      Nat.succ_sub_succ_eq_sub,add_comm,zero_add]
   | succ w =>
     simp only [Qhn,Nat.succ_ne_zero,if_false,add_zero,ih,
      Nat.sub_zero,Nat.succ_sub_succ_eq_sub,add_comm,zero_add]
end A022558
namespace A022558
open Finset PowerSeries
noncomputable def Qdh (h:ℕ→ ℕ→ ℤ):Qdk :=
 collect fun l=>Qt (Qcn h l)*Qbc h l
private theorem Qjc (u:ℕ→ ℕ→ ℕ→ ℤ) (n l w:ℕ) :
 coeff n (X*Q6 u l w)=if n=0 then 0 else (u l n w:ℚ):=by
 cases n<;> simp [Q6]
theorem Qhp (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ)
 (hzero:∀ n w,n< w→ h n w=0)
 (hP:∀ l w,extract w (Qbc h l) =∑j∈range (l+1),X*Q6 u (l-j) (w-j))
 (n w:ℕ):((coeff n (Qdh h)).coeff w) =
   ∑ k∈range n,∑ l∈range (k+1),((h k l:ℚ)-h k (l+1)) *
     ∑ j∈range (l+1),(u (l-j) (n-k) (w-j):ℚ):=by
 have row (l:ℕ):((coeff n (Qt (Qcn h l)*Qbc h l)).coeff w) =
  ∑ k∈range (n+1),((h k l:ℚ)-h k (l+1)) *
    ∑ j∈range (l+1),(if n-k=0 then 0 else (u (l-j) (n-k) (w-j):ℚ)):=by
  rw [←Qdn,Qhh,hP,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Qcn,Qjc]
 simp only [Qdh,Qgi,Polynomial.finsetSum_coeff,row]
 rw [sum_comm,sum_range_succ]
 simp only [Nat.sub_self,if_true,sum_const_zero,mul_zero,add_zero]
 apply sum_congr rfl
 intro k hk
 have hkn:=mem_range.mp hk
 simp only [show n-k≠0 by omega,if_false]
 symm
 refine sum_subset (range_mono (by omega)) fun l _ hl=>?_
 have hkl:k< l:=by simpa [mem_range] using hl
 simp [hzero k l hkl,hzero k (l+1) (by omega:k< l+1)]
private noncomputable def diagonal:Qdk:=PowerSeries.mk fun n=>Polynomial.X^n
private theorem Qn7:(1-X*Qbd)*diagonal=1:=by
 apply PowerSeries.ext
 intro n
 rw [sub_mul,one_mul,mul_assoc,map_sub]
 cases n with
 | zero=>simp [diagonal,coeff_zero_X_mul]
 | succ n =>
    simp [diagonal,pow_succ',coeff_C_mul,coeff_one,Nat.succ_ne_zero]
theorem Qpj (h:ℕ→ ℕ→ ℤ) (u:ℕ→ ℕ→ ℕ→ ℤ)
 (h0:h 0 0=1) (hzero:∀ n w,n< w→ h n w=0)
 (hrec : ∀ n w:ℕ,h (n+1) w=(if w=n+1 then 1 else h n w) +
   ∑ k∈range n,∑ l∈range (k+1),(h k l-h k (l+1)) *
     ∑ j∈range (l+1),u (l-j) (n-k) (w-j))
 (hP:∀ l w,extract w (Qbc h l) =∑j∈range (l+1),X*Q6 u (l-j) (w-j)) :
 (1-X*Qbd)*(rows h-1-X*rows h-X*Qdh h)=X*Qbd:=by
 have hDiag:rows h-X*(rows h+Qdh h)=diagonal:=by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>simp [diagonal,coeff_zero_eq_constantCoeff_apply,Qfx h h0 hzero]
  | succ n =>
    apply Polynomial.ext
    intro w
    simp only [map_sub,coeff_succ_X_mul,map_add,Polynomial.coeff_sub,Polynomial.coeff_add,
     Qdo h hzero,Qhp h u hzero hP,diagonal,coeff_mk,Polynomial.coeff_X_pow]
    have eq:=congrArg (Int.castRingHom ℚ) (hrec n w)
    simp only [map_add,map_sum,map_sub,map_mul] at eq
    by_cases hw:w=n+1
    · subst w
      simp only [if_true,map_one] at eq
      simp only [if_true,hzero n (n+1) (by omega),Int.cast_zero,zero_add]
      linear_combination eq
    · simp only [if_neg hw] at eq ⊢
      linear_combination eq
 linear_combination (1-X*Qbd)*hDiag+Qn7
end A022558
namespace A022558
open PowerSeries
theorem Qey (a:ℕ→ ℤ) (h₀:a 0=1) (H:Qdk)
 (hH:constantCoeff H=1)
 (hQ : let F:=PowerSeries.map Polynomial.C (PowerSeries.mk fun n=>(a n:ℚ))
       let y:=C (Polynomial.X:Polynomial ℚ)
       (1-X*y)*H*((y+1)*F-H)=y*F) (k:ℕ) :
 ((k:ℤ)+4)*a (k+4)=(7*k+6)*a (k+3)+(8*k+28)*a (k+2):=by
 let F:PowerSeries ℚ:=PowerSeries.mk fun n=>(a n:ℚ)
 let Y:=Q7 T H
 let DY:=Q7 T (Q2 H)
 have hQuad:=congrArg (Q7 T) hQ
 simp only [map_sub,map_mul,map_add,map_one,Qfe,Qhe,
  Polynomial.eval₂_X,Qev] at hQuad
 have hdQ:=congrArg Q2 hQ
 simp only [Qlp,Qlr,Qln,Qm5,Qlo,
  Qlq,Qic,mul_one,zero_mul,mul_zero,zero_add,add_zero,
  zero_sub,one_mul] at hdQ
 have hdEval:=congrArg (Q7 T) hdQ
 simp only [map_sub,map_mul,map_add,map_one,map_neg,Qfe,Qhe,
  Polynomial.eval₂_X,Qev] at hdEval
 have hDiff:-X*Y*((T+1)*F-Y)+(1-X*T) *
  (DY*((T+1)*F-2*Y)+Y*F)=F:=by
  dsimp only [F,Y,DY]
  linear_combination hdEval
 have hy₀:constantCoeff Y=1:=by simp [Y,Qet,hH]
 have hdy₀:constantCoeff DY=0:=by
  have hh:constantCoeff (Q2 H)=Polynomial.derivative (constantCoeff H):=by
   rw [←coeff_zero_eq_constantCoeff_apply (Q2 H),Q2,coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  simp [DY,Qet,hh,hH]
 have hf₀:constantCoeff F=1:=by simp [F,h₀]
 exact Qh9 a T T_eq T_zero
  (Qio Y DY F hy₀ hdy₀ hf₀ hQuad hDiff) k
end A022558
namespace A022558
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology
private theorem Qhw (H:Qdk):Q7 0 H=extract 0 H:=by
 letI:UniformSpace ℚ:=⊥
 haveI:DiscreteTopology ℚ:=discreteTopology_bot ℚ
 letI:UniformSpace (Polynomial ℚ):=⊥
 haveI:DiscreteTopology (Polynomial ℚ):=discreteTopology_bot (Polynomial ℚ)
 let φ:=Polynomial.eval₂RingHom (C (R:=ℚ)) (0:PS)
 have hp:Continuous φ:=continuous_of_discreteTopology
 have hx:HasEval (X:PS):=HasEval.X
 rw [Q7,coe_eval₂Hom]
 apply (hasSum_eval₂ hp hx H).unique
 have e (n:ℕ):C ((coeff n H).coeff 0)*X^n=monomial n ((coeff n H).coeff 0):=by
  apply PowerSeries.ext
  intro j
  simp only [coeff_C_mul,coeff_X_pow,coeff_monomial]
  split_ifs<;> simp
 simpa [φ,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_at_zero,e]
  using hasSum_of_monomials_self (extract 0 H)
noncomputable def Qjj (h:ℕ→ ℕ→ ℤ):PS :=
 collect fun l=>Qcn h l*Qby (ratio h) l
theorem Qjr (h:ℕ→ ℕ→ ℤ) (hzero:∀ n w,n< w→ h n w=0) :
 (Qbd - Qt (ratio h))*Qdh h =
   (Qbd-Qt (ratio h))*Qbe h*rows h +
   (Qdd h-Qbe h+Qt (Qcd h-1)) *
     (rows h-Qt (Qjj h)):=by
 letI:TopologicalSpace (Polynomial ℚ):=⊥
 haveI:DiscreteTopology (Polynomial ℚ):=discreteTopology_bot (Polynomial ℚ)
 let r:=Qt (ratio h)
 let b:=Qdd h-Qbe h+Qt (Qcd h-1)
 let d:=fun l=>Qt (Qcn h l)
 let t:=Qbd
 have hd:Qbp d:=Qha h hzero
 have hp:Qbp (fun l=>d l*Qbc h l):=support_mul hd (Qbc h)
 have ht:Qbp (fun l=>d l*Qby t l):=support_mul hd (Qby t)
 have hr:Qbp (fun l=>d l*Qby r l):=support_mul hd (Qby r)
 have htr:Qbp (fun l=>d l*Qby t l-d l*Qby r l):=by
  intro n l hnl
  simp [ht n l hnl,hr n l hnl]
 have hu (l:ℕ):Q1 h (l+1)-Q1 h 1 =
  r*(Q1 h l-Q1 h 0):=by
  simp [Q1,r]
 have hq (l:ℕ):Qbc h (l+1)=Q1 h (l+1)+t*Qbc h l +
  Qt (Qcd h-1)*Qby r l:=rfl
 have hb:Q1 h 1-Q1 h 0+Qt (Qcd h-1)=b:=by
  simp [Q1,b]
 have helim (l:ℕ):(t-r)*(d l*Qbc h l) =
  ((t-r)*Qbe h)*(d l*Qby t l)+b*(d l*Qby t l-d l*Qby r l):=by
  have he:=Qkg hu (rfl:Qbc h 0=Q1 h 0) hq l
  rw [hb,show Q1 h 0=Qbe h from rfl] at he
  linear_combination d l*he
 have hrSum:collect (fun l=>d l*Qby r l)=Qt (Qjj h):=by
  simp only [d,r,Qme,← map_mul]
  exact Qob Polynomial.C _
 change (t-r)*collect (fun l=>d l*Qbc h l)=_
 rw [←Qhq hp,show (fun l=>(t-r)*(d l*Qbc h l))=_ from funext helim,
  Qoc,Qhq ht,Qhq htr,Qoa,hrSum]
 rw [show collect (fun l=>d l*Qby t l)=rows h from Qhr h hzero]
theorem Qm7:OMA.R_oeis_a022558_R1_H2_R1.H4:=by
 intro h u h0 hzero hrec hinit hconv k
 obtain ⟨h1,h2⟩:=Qif h u h0 hzero hrec hinit
 have h10:h 1 0=1:=(h1 0).trans h0
 obtain ⟨hr0,hr,hr₁⟩:=Qj9 h h0 h10 h2
 have ha:tail h≠0:=by
  intro hh
  have e:=congrArg (constantCoeff (R:=ℚ)) hh
  simp [tail,h10] at e
 have hlin:=Qmu h u (ratio h) ha hr (Qo1 h u hconv)
 have hp:=Qlm h u h0 hzero h1 hinit hr hlin
 have hRow:=Qpj h u h0 hzero hrec hp
 have hC:=Qjr h hzero
 have hb:=Qkh h h0 hzero
 let f:=Qcd h
 let r:=ratio h
 let s:=Qjj h
 let H:=rows h
 let F:=Qt f
 let R:=Qt r
 let S:=Qt s
 have hP:(Qbd-R)*((1-X*Qbd)*(H-1-X*H^2)-X*Qbd) =
  (1-X*Qbd)*((1-X-X*Qbd)*H-1)*(H-S):=by
  dsimp only [R,H,S,r,s]
  unfold Qbe at hC hb
  linear_combination (Qbd-Qt (ratio h))*hRow+(1-X*Qbd)*X*hC +
   (1-X*Qbd)*(rows h-Qt (Qjj h))*hb
 have hf0:Q7 0 H=f:=by
  rw [Qhw]
  apply PowerSeries.ext
  intro n
  simp [H,f,Qdo h hzero,Qcd]
 have ht0:Q7 0 Qbd=0:=by simp
 have hP0:=congrArg (Q7 0) hP
 simp only [map_mul,map_sub,map_pow,map_one,Qfe,hf0,ht0,
  R,S,Qev,mul_zero,sub_zero,zero_sub,one_mul] at hP0
 have hfne:f-1≠0:=by
  intro hh
  have e:=congrArg (coeff (R:=ℚ) 1) hh
  simp [f,Qcd,h10,coeff_one] at e
 have hrne:r≠0:=by
  intro hh
  have e:=congrArg (constantCoeff (R:=ℚ)) hh
  simp [r,hr0] at e
 have hs:s=r:=Qlk X_ne_zero hfne hrne hr₁ hP0
 have hrP:(1-X)*F-1=X*R*(F-1):=by
  simpa only [map_mul,map_sub,map_one,map_X,F,R]
   using congrArg Qt hr₁
 have hn:1-X*(R+1)≠0:=by
  intro hh
  have e:=congrArg (constantCoeff (R:=Polynomial ℚ)) hh
  simp at e
 have hQ:(1-X*Qbd)*H*((Qbd+1)*F-H)=Qbd*F:=by
  have hSR:S=R:=congrArg Qt hs
  rw [hSR] at hP
  exact Qir hn hrP hP
 exact Qey (fun n=>h n 0) h0 H (Qfx h h0 hzero) hQ k
end A022558
theorem Qlc:OMA.R_oeis_a022558_R1_H2_R1.H4:=A022558.Qm7
end
section
namespace OMA.R_oeis_a022558_R1_H2_R1_H3_R1
def H1 : Prop :=
 ∀ (u E : ℕ→ ℕ→ ℕ→ ℤ),
   (∀ l m w:ℕ,u l m w=(Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
        (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
        (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
        w≤ l+1+m∧∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ k m w:ℕ,E k m w=(Nat.card {p:Equiv.Perm (Fin (k+1+m)) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        (∀ i:Fin (k+1+m),i.val=k+m→ (p i).val=k) ∧
        (∀ i j:Fin (k+1+m),i< j→ (p i).val< k→ (p j).val< k→ p i< p j) ∧
        (∀ i j:Fin (k+1+m),j.val=i.val+1→ (p i).val< k→ k≤ (p j).val) ∧
        (∀ i:Fin (k+1+m),i.val=0→ k≤ (p i).val) ∧
        (∀ i:Fin (k+1+m),i.val+2=k+1+m→ k≤ (p i).val) ∧
        w≤ k+1+m∧∀ i j:Fin (k+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   ∀ l m w:ℕ,1≤ m →
     u l m w =∑k∈Finset.range (l+1),((l.choose k:ℕ):ℤ)*E k m w
def H2 : Prop :=
 ∀ (h : ℕ→ ℕ→ ℤ) (E:ℕ→ ℕ→ ℕ→ ℤ),
   (∀ n w:ℕ,h n w=(Nat.card {p:Equiv.Perm (Fin n) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        w≤ n∧∀ i j:Fin (n),i< j→ j.val< w→ p i< p j}:ℤ)) →
   (∀ k m w:ℕ,E k m w=(Nat.card {p:Equiv.Perm (Fin (k+1+m)) //
       OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
        OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
        (∀ i:Fin (k+1+m),i.val=k+m→ (p i).val=k) ∧
        (∀ i j:Fin (k+1+m),i< j→ (p i).val< k→ (p j).val< k→ p i< p j) ∧
        (∀ i j:Fin (k+1+m),j.val=i.val+1→ (p i).val< k→ k≤ (p j).val) ∧
        (∀ i:Fin (k+1+m),i.val=0→ k≤ (p i).val) ∧
        (∀ i:Fin (k+1+m),i.val+2=k+1+m→ k≤ (p i).val) ∧
        w≤ k+1+m∧∀ i j:Fin (k+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   ∀ k m w:ℕ,
     ∑ j∈Finset.range m,h (j+1) 0*E (k+2) (m-j) w =
       ∑ j∈Finset.range m,(h (j+2) 0-2*h (j+1) 0)*E (k+1) (m-j) w
theorem Ql4 (f:ℕ→ ℤ) (l:ℕ) :
 ∑ k∈Finset.range (l+1),((l.choose k:ℕ):ℤ)*f k =
   f 0+∑ k∈Finset.range l,((l.choose (k+1):ℕ):ℤ)*f (k+1):=by
 rw [Finset.sum_range_succ']
 simp [add_comm]
theorem Qr4 (A B:ℕ→ ℤ) (hAB:∀ k,A (k+1)+A (k+2)=B (k+1)) (l:ℕ) :
 ∑ k∈Finset.range (l+2),(((l+1).choose k:ℕ):ℤ)*A k-(A 0+A 1) =
   ∑ k∈Finset.range (l+1),((l.choose k:ℕ):ℤ)*B k-B 0:=by
 have e1:=Ql4 A (l+1)
 have e2:∑ k∈Finset.range (l+1),(((l+1).choose (k+1):ℕ):ℤ)*A (k+1) =
  ∑ k∈Finset.range (l+1),((l.choose k:ℕ):ℤ)*A (k+1) +
  ∑ k∈Finset.range (l+1),((l.choose (k+1):ℕ):ℤ)*A (k+1):=by
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _=>?_)
  rw [Nat.choose_succ_succ']
  push_cast; ring
 have e3:∑ k∈Finset.range (l+1),((l.choose (k+1):ℕ):ℤ)*A (k+1) =
  ∑ k∈Finset.range l,((l.choose (k+1):ℕ):ℤ)*A (k+1):=by
  rw [Finset.sum_range_succ]
  simp
 have e4:=Ql4 (fun k=>A (k+1)) l
 have e5:=Ql4 B l
 have e6:∑ k∈Finset.range l,((l.choose (k+1):ℕ):ℤ)*A (k+1+1) +
  ∑ k∈Finset.range l,((l.choose (k+1):ℕ):ℤ)*A (k+1) =
  ∑ k∈Finset.range l,((l.choose (k+1):ℕ):ℤ)*B (k+1):=by
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _=>?_)
  rw [←hAB k]; ring
 rw [e1,e2,e3,e4,e5]
 linarith [e6]
theorem main:H1→ H2→ OMA.R_oeis_a022558_R1_H2_R1.H3:=by
 intro h1 h2 h u hh hu l m w
 obtain ⟨E, hE⟩:∃ E:ℕ→ ℕ→ ℕ→ ℤ,(∀ k m w:ℕ,E k m w=(Nat.card {p:Equiv.Perm (Fin (k+1+m)) //
  OMA.S_oeis_a022558.AvoidsPattern p ![2,1,4,3] ∧
   OMA.S_oeis_a022558.AvoidsPattern p ![4,1,5,2,6,3] ∧
   (∀ i:Fin (k+1+m),i.val=k+m→ (p i).val=k) ∧
   (∀ i j:Fin (k+1+m),i< j→ (p i).val< k→ (p j).val< k→ p i< p j) ∧
   (∀ i j:Fin (k+1+m),j.val=i.val+1→ (p i).val< k→ k≤ (p j).val) ∧
   (∀ i:Fin (k+1+m),i.val=0→ k≤ (p i).val) ∧
   (∀ i:Fin (k+1+m),i.val+2=k+1+m→ k≤ (p i).val) ∧
   w≤ k+1+m∧∀ i j:Fin (k+1+m),i< j→ j.val< w→ p i< p j}:ℤ)):=⟨_,fun _ _ _=>rfl⟩
 have H1':=h1 u E hu hE
 have H2':=h2 h E hh hE
 have hu':∀ l' j:ℕ,j∈Finset.range m →
  u l' (m-j) w =∑k∈Finset.range (l'+1),((l'.choose k:ℕ):ℤ)*E k (m-j) w:=by
  intro l' j hj
  rw [Finset.mem_range] at hj
  exact H1' l' (m-j) w (by omega)
 set A:ℕ→ ℤ:=fun k=>∑ j∈Finset.range m,h (j+1) 0*E k (m-j) w with hA
 set B:ℕ→ ℤ:=fun k=>∑ j∈Finset.range m,(h (j+2) 0-h (j+1) 0)*E k (m-j) w with hB
 have hAB:∀ k,A (k+1)+A (k+2)=B (k+1):=by
  intro k
  simp only [hA,hB]
  rw [H2' k m w,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _=>?_)
  ring
 have hL:∑ j∈Finset.range m,h (j+1) 0*(u (l+1) (m-j) w-u 1 (m-j) w) =
  ∑ k∈Finset.range (l+2),(((l+1).choose k:ℕ):ℤ)*A k-(A 0+A 1):=by
  simp only [hA,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j hj=>?_)
  rw [hu' (l+1) j hj,hu' 1 j hj,show∑k∈Finset.range (1+1),((Nat.choose 1 k:ℕ):ℤ)*E k (m-j) w
   = E 0 (m-j) w+E 1 (m-j) w by simp [Finset.sum_range_succ],mul_sub,Finset.mul_sum,mul_add]
  congr 1
  exact Finset.sum_congr rfl (fun _ _=>by ring)
 have hR:∑ j∈Finset.range m,(h (j+2) 0-h (j+1) 0)*(u l (m-j) w-u 0 (m-j) w) =
  ∑ k∈Finset.range (l+1),((l.choose k:ℕ):ℤ)*B k-B 0:=by
  simp only [hB,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j hj=>?_)
  rw [hu' l j hj,hu' 0 j hj,show∑k∈Finset.range (0+1),((Nat.choose 0 k:ℕ):ℤ)*E k (m-j) w
   = E 0 (m-j) w by simp,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _=>by ring)
 rw [hL,hR]
 exact Qr4 A B hAB l
end OMA.R_oeis_a022558_R1_H2_R1_H3_R1
end
section
namespace OMA_a022558_R1_H2_R1_H3_R1_H1_Aux
open Finset Equiv
open scoped BigOperators
open OMA.S_oeis_a022558 (AvoidsPattern)
private def Ql {N:ℕ} (sz:Fin N→ ℕ) (i:Fin N):ℕ :=
 ∑ j∈Finset.univ.filter (fun j:Fin N=>j< i),sz j
private lemma Qia {N:ℕ} (sz:Fin N→ ℕ) {i j:Fin N} (hij:i< j) :
 Ql sz i+sz i≤ Ql sz j:=by
 unfold Ql
 have hnot:i∉Finset.univ.filter (fun k:Fin N=>k< i):=by simp
 have hsub:insert i (Finset.univ.filter (fun k:Fin N=>k< i)) ⊆
  Finset.univ.filter (fun k:Fin N=>k< j):=by
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
  rcases hk with rfl | hki
  · exact hij
  · exact lt_trans hki hij
 have hle:=Finset.sum_le_sum_of_subset (f:=sz) hsub
 rw [Finset.sum_insert hnot,add_comm] at hle
 exact hle
private lemma Qi2 {N:ℕ} (sz:Fin N→ ℕ) (i:Fin N) :
 Ql sz i+sz i≤∑j:Fin N,sz j:=by
 unfold Ql
 have hnot:i∉Finset.univ.filter (fun k:Fin N=>k< i):=by simp
 have hsub:insert i (Finset.univ.filter (fun k:Fin N=>k< i))⊆Finset.univ :=
  Finset.subset_univ _
 have hle:=Finset.sum_le_sum_of_subset (f:=sz) hsub
 rw [Finset.sum_insert hnot,add_comm] at hle
 exact hle
private lemma Qfd {N:ℕ} (sz:Fin N→ ℕ) (i:Fin N) (hi:i.val+1< N) :
 Ql sz ⟨i.val+1,hi⟩=Ql sz i+sz i:=by
 unfold Ql
 have hnot:i∉Finset.univ.filter (fun k:Fin N=>k< i):=by simp
 have heq:Finset.univ.filter (fun k:Fin N=>k< (⟨i.val+1,hi⟩:Fin N)) =
  insert i (Finset.univ.filter (fun k:Fin N=>k< i)):=by
  ext k
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.lt_def,Fin.ext_iff]
  omega
 rw [heq,Finset.sum_insert hnot,add_comm]
private lemma Qgw {N:ℕ} (hN:0< N) (sz:Fin N→ ℕ) :
 Ql sz ⟨0,hN⟩=0:=by
 unfold Ql
 have hempty:Finset.univ.filter (fun k:Fin N=>k< (⟨0,hN⟩:Fin N))=∅:=by
  ext k
  simp [Fin.lt_def]
 rw [hempty,Finset.sum_empty]
private def Qie {N:ℕ} {sz:Fin N→ ℕ} (x y:Σ i:Fin N,Fin (sz i)):Prop :=
 x.1< y.1∨(x.1=y.1∧x.2.val< y.2.val)
private def Qfc {N:ℕ} (sz:Fin N→ ℕ) (x:Σ i:Fin N,Fin (sz i)) :
 Fin (∑ i:Fin N,sz i) :=
 ⟨Ql sz x.1+x.2.val,by
   have h1:=Qi2 sz x.1
   have h2:=x.2.isLt
   omega⟩
private lemma Qbt {N:ℕ} (sz:Fin N→ ℕ)
 {x y:Σ i:Fin N,Fin (sz i)} (h:Qie x y) :
 Qfc sz x< Qfc sz y:=by
 show Ql sz x.1+x.2.val< Ql sz y.1+y.2.val
 rcases h with h1 | ⟨h1,h2⟩
 · have hle:=Qia sz h1
   have hlt:=x.2.isLt
   omega
 · have hps:Ql sz x.1=Ql sz y.1:=congrArg (Ql sz) h1
   omega
private lemma Qh8 {N:ℕ} (sz:Fin N→ ℕ) :
 Function.Injective (Qfc sz):=by
 intro x y hxy
 by_contra hne
 rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
 · exact ne_of_lt (Qbt sz (Or.inl hlt)) hxy
 · rcases x with ⟨i,r₁⟩
   rcases y with ⟨j,r₂⟩
   dsimp only at heq
   subst heq
   have hrne:r₁.val≠r₂.val:=fun hv=>hne (by congr 1; exact Fin.ext hv)
   rcases lt_or_gt_of_ne hrne with hlt | hgt
   · exact ne_of_lt (Qbt sz (x:=⟨i,r₁⟩) (y:=⟨i,r₂⟩) (Or.inr ⟨rfl,hlt⟩)) hxy
   · exact ne_of_gt (Qbt sz (x:=⟨i,r₂⟩) (y:=⟨i,r₁⟩) (Or.inr ⟨rfl,hgt⟩)) hxy
 · exact ne_of_gt (Qbt sz (Or.inl hgt)) hxy
private noncomputable def Qo {N:ℕ} (sz:Fin N→ ℕ) :
 (Σ i:Fin N,Fin (sz i)) ≃ Fin (∑ i:Fin N,sz i) :=
 Equiv.ofBijective (Qfc sz)
  ((Fintype.bijective_iff_injective_and_card (Qfc sz)).mpr
    ⟨Qh8 sz,by simp⟩)
private lemma Qbj {N:ℕ} (sz:Fin N→ ℕ)
 (x y:Σ i:Fin N,Fin (sz i)) :
 Qo sz x< Qo sz y↔Qie x y:=by
 constructor
 · intro hlt
   rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
   · exact Or.inl h1
   · rcases x with ⟨i,r₁⟩
     rcases y with ⟨j,r₂⟩
     dsimp only at h1
     subst h1
     rcases lt_trichotomy r₁.val r₂.val with hr | hr | hr
     · exact Or.inr ⟨rfl,hr⟩
     · have heq:(⟨i,r₁⟩:Σ i:Fin N,Fin (sz i))=⟨i,r₂⟩:=by congr 1; exact Fin.ext hr
       rw [heq] at hlt
       exact (lt_irrefl _ hlt).elim
     · exfalso
       have hgt:=Qbt sz (x:=⟨i,r₂⟩) (y:=⟨i,r₁⟩) (Or.inr ⟨rfl,hr⟩)
       exact not_lt_of_gt hgt hlt
   · exfalso
     have hgt:=Qbt sz (Or.inl h1)
     exact not_lt_of_gt hgt hlt
 · exact Qbt sz
private def Qy (l m:ℕ) (S:Finset (Fin l)):Finset (Fin (l+1+m)) :=
 Finset.univ.filter (fun v:Fin (l+1+m) =>
  (∃ hv:v.val< l,(⟨v.val,hv⟩:Fin l)∈S)∨l≤ v.val)
private lemma Qcy (l m:ℕ) (S:Finset (Fin l)) :
 (Qy l m S).card=S.card+1+m:=by
 let fA:Fin l ↪ Fin (l+1+m) :=
  ⟨fun v=>⟨v.val,by have:=v.isLt; omega⟩,fun a b h=>Fin.ext (Fin.mk.inj h)⟩
 let fB:Fin (1+m) ↪ Fin (l+1+m) :=
  ⟨fun v=>⟨l+v.val,by have:=v.isLt; omega⟩,fun a b h=>Fin.ext (by
    have h1:l+a.val=l+b.val:=Fin.mk.inj h
    omega)⟩
 let A:Finset (Fin (l+1+m)):=S.map fA
 let B:Finset (Fin (l+1+m)):=(Finset.univ:Finset (Fin (1+m))).map fB
 have hdisj:Disjoint A B:=by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  simp only [A,B,Finset.mem_map] at hxA hxB
  rcases hxA with ⟨a,_,rfl⟩
  rcases hxB with ⟨b,_,hb⟩
  have h1:l+b.val=a.val:=congrArg Fin.val hb
  have h2:=a.isLt
  omega
 have heq:Qy l m S=A∪B:=by
  ext v
  simp only [Qy,A,B,Finset.mem_filter,Finset.mem_univ,true_and,
   Finset.mem_union,Finset.mem_map]
  constructor
  · rintro (⟨hv,hS⟩ | hge)
    · exact Or.inl ⟨⟨v.val,hv⟩,hS,Fin.ext rfl⟩
    · exact Or.inr ⟨⟨v.val-l,by have:=v.isLt; omega⟩,
       Fin.ext (by change l+(v.val-l)=v.val; omega)⟩
  · rintro (⟨a,ha,rfl⟩ | ⟨b,rfl⟩)
    · exact Or.inl ⟨a.isLt,ha⟩
    · exact Or.inr (by change l≤ l+b.val; omega)
 rw [heq,Finset.card_union_of_disjoint hdisj,Finset.card_map,Finset.card_map,
  Finset.card_univ,Fintype.card_fin]
 omega
private noncomputable def Qk (l m:ℕ) (S:Finset (Fin l)) :
 Fin (S.card+1+m) ↪o Fin (l+1+m) :=
 (Qy l m S).orderEmbOfFin (Qcy l m S)
private lemma Qg7 (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m)) :
 Qk l m S j∈Qy l m S :=
 Finset.orderEmbOfFin_mem (Qy l m S) (Qcy l m S) j
private lemma Qc4 (l m:ℕ) (S:Finset (Fin l)) :
 Set.range (Qk l m S)=(Qy l m S:Set (Fin (l+1+m))) :=
 Finset.range_orderEmbOfFin (Qy l m S) (Qcy l m S)
private lemma Qdg (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m))
 (hj:S.card≤ j.val):(Qk l m S j).val=j.val+(l-S.card):=by
 have hS_le:S.card≤ l:=by
  have:=Finset.card_le_univ S
  simpa using this
 have hcard_lt:((Qy l m S).filter (fun v=>v< Qk l m S j)).card=j.val:=by
  have hbij:((Qy l m S).filter (fun v=>v< Qk l m S j)).card =
   ((Finset.univ:Finset (Fin (S.card+1+m))).filter (fun i=>i< j)).card:=by
   refine Finset.card_bij (fun v hv=>?_) ?_ ?_ ?_
   · have hv_mem:v∈Set.range (Qk l m S):=by
      rw [Qc4]
      exact (Finset.mem_filter.mp hv).1
     exact Classical.choose hv_mem
   · intro v hv
     have hv_mem:v∈Set.range (Qk l m S):=by
      rw [Qc4]
      exact (Finset.mem_filter.mp hv).1
     have hspec:=Classical.choose_spec hv_mem
     simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hv ⊢
     rw [←(Qk l m S).lt_iff_lt,hspec]
     exact hv.2
   · intro v₁ hv₁ v₂ hv₂ heq
     have hm₁:v₁∈Set.range (Qk l m S):=by rw [Qc4]; exact (Finset.mem_filter.mp hv₁).1
     have hm₂:v₂∈Set.range (Qk l m S):=by rw [Qc4]; exact (Finset.mem_filter.mp hv₂).1
     rw [←Classical.choose_spec hm₁,← Classical.choose_spec hm₂,heq]
   · intro i hi
     simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
     refine ⟨Qk l m S i,Finset.mem_filter.mpr ⟨Qg7 l m S i,(Qk l m S).strictMono hi⟩,?_⟩
     have hm:Qk l m S i∈Set.range (Qk l m S):=⟨i,rfl⟩
     exact (Qk l m S).injective (Classical.choose_spec hm)
  rw [hbij]
  have hfin:(Finset.univ.filter (fun i:Fin (S.card+1+m)=>i< j)).card=j.val:=by
   have hsub:(Finset.univ.filter (fun i:Fin (S.card+1+m)=>i< j)).image Fin.val =
    Finset.range j.val:=by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,
     Finset.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact hi
    · intro hx; exact ⟨⟨x,by omega⟩,hx,rfl⟩
   rw [←Finset.card_image_of_injective _ Fin.val_injective,hsub,Finset.card_range]
  exact hfin
 have hcard_low:((Qy l m S).filter (fun v=>v.val< l)).card=S.card:=by
  refine Finset.card_bij (fun v hv=>⟨v.val,(Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
  · intro v hv
    have h1:=(Finset.mem_filter.mp hv).1
    have h2:=(Finset.mem_filter.mp hv).2
    simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and] at h1
    rcases h1 with ⟨hv',hS⟩ | hge
    · exact hS
    · omega
  · intro v₁ _ v₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro a ha
    refine ⟨⟨a.val,by omega⟩,?_,Fin.ext rfl⟩
    simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨Or.inl ⟨a.isLt,ha⟩,a.isLt⟩
 have hge_l:l≤ (Qk l m S j).val:=by
  by_contra hlt
  push Not at hlt
  have hsub:insert (Qk l m S j) ((Qy l m S).filter (fun v=>v< Qk l m S j)) ⊆
   (Qy l m S).filter (fun v=>v.val< l):=by
   intro v hv
   simp only [Finset.mem_insert,Finset.mem_filter] at hv ⊢
   rcases hv with rfl | ⟨hm,hvl⟩
   · exact ⟨Qg7 l m S j,hlt⟩
   · exact ⟨hm,lt_trans hvl hlt⟩
  have hnot:Qk l m S j∉(Qy l m S).filter (fun v=>v< Qk l m S j):=by simp
  have hc:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot,hcard_lt,hcard_low] at hc
  omega
 have hsplit:(Qy l m S).filter (fun v=>v< Qk l m S j) =
  (Qy l m S).filter (fun v=>v.val< l) ∪
  Finset.univ.filter (fun v:Fin (l+1+m)=>l≤ v.val∧v.val< (Qk l m S j).val):=by
  ext v
  simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Fin.lt_def]
  constructor
  · rintro ⟨hm,hlt⟩
    by_cases hvl:v.val< l
    · exact Or.inl ⟨hm,hvl⟩
    · exact Or.inr ⟨by omega,hlt⟩
  · rintro (⟨hm,hvl⟩ | ⟨hge,hlt⟩)
    · exact ⟨hm,by omega⟩
    · exact ⟨Or.inr hge,hlt⟩
 have hdisj:Disjoint ((Qy l m S).filter (fun v=>v.val< l))
  (Finset.univ.filter (fun v:Fin (l+1+m)=>l≤ v.val∧v.val< (Qk l m S j).val)):=by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [Finset.mem_filter] at h1 h2
  omega
 have hmid:(Finset.univ.filter (fun v:Fin (l+1+m) =>
  l≤ v.val∧v.val< (Qk l m S j).val)).card=(Qk l m S j).val-l:=by
  have himg:(Finset.univ.filter (fun v:Fin (l+1+m) =>
   l≤ v.val∧v.val< (Qk l m S j).val)).image Fin.val =
   Finset.Ico l (Qk l m S j).val:=by
   ext x
   simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico]
   constructor
   · rintro ⟨v,hv,rfl⟩; exact hv
   · intro hx; exact ⟨⟨x,by have:=(Qk l m S j).isLt; omega⟩,hx,rfl⟩
  rw [←Finset.card_image_of_injective _ Fin.val_injective,himg,Nat.card_Ico]
 rw [hsplit,Finset.card_union_of_disjoint hdisj,hcard_low,hmid] at hcard_lt
 omega
private lemma Qb9 (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m)) :
 (Qk l m S j).val< l↔j.val< S.card:=by
 have hS_le:S.card≤ l:=by simpa using Finset.card_le_univ S
 constructor
 · intro hlt
   by_contra hge
   push Not at hge
   have heq:=Qdg l m S j hge
   omega
 · intro hlt
   have hk_eq:(Qk l m S ⟨S.card,by omega⟩).val=l:=by
    have:=Qdg l m S ⟨S.card,by omega⟩ le_rfl
    dsimp at this
    omega
   have hst:Qk l m S j< Qk l m S ⟨S.card,by omega⟩ :=
    (Qk l m S).strictMono (show j< ⟨S.card,by omega⟩ by exact hlt)
   have hval:(Qk l m S j).val< (Qk l m S ⟨S.card,by omega⟩).val:=hst
   omega
private lemma Qdx (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m)) :
 (Qk l m S j).val=l↔j.val=S.card:=by
 have hS_le:S.card≤ l:=by simpa using Finset.card_le_univ S
 constructor
 · intro heq
   by_cases hlt:j.val< S.card
   · have:=(Qb9 l m S j).mpr hlt; omega
   · have:=Qdg l m S j (by omega); omega
 · intro heq
   have:=Qdg l m S j (by omega); omega
private lemma Qc9 (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m)) :
 l< (Qk l m S j).val↔S.card< j.val:=by
 have hlt:=Qb9 l m S j
 have heq:=Qdx l m S j
 omega
private noncomputable def Qx (l m:ℕ) (S:Finset (Fin l))
 (j:Fin (S.card+1+m)):ℕ :=
 if h:j.val=0 then (Qk l m S j).val+1
 else (Qk l m S j).val-(Qk l m S ⟨j.val-1,by omega⟩).val
private lemma Qr (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m)) :
 0< Qx l m S j:=by
 unfold Qx
 split_ifs with h
 · omega
 · have hlt:(⟨j.val-1,by omega⟩:Fin (S.card+1+m))< j:=by
    show j.val-1< j.val; omega
   have hst:(Qk l m S ⟨j.val-1,by omega⟩).val< (Qk l m S j).val :=
    (Qk l m S).strictMono hlt
   omega
private lemma Qda (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m))
 (hj:S.card< j.val):Qx l m S j=1:=by
 have hS_le:S.card≤ l:=by simpa using Finset.card_le_univ S
 unfold Qx
 have hne:j.val≠0:=by omega
 rw [dif_neg hne]
 have h1:=Qdg l m S j (by omega)
 have h2:=Qdg l m S ⟨j.val-1,by omega⟩ (by dsimp; omega)
 dsimp at h2
 omega
private lemma Q4 (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m)) :
 Ql (Qx l m S) j+Qx l m S j=(Qk l m S j).val+1:=by
 rcases j with ⟨jv,hjv⟩
 induction jv with
 | zero =>
   rw [Qgw (by omega) (Qx l m S),zero_add]
   simp [Qx]
 | succ t ih =>
   have hprev:=ih (by omega)
   rw [Qfd (Qx l m S) ⟨t,by omega⟩ hjv,hprev]
   have hne:t+1≠0:=by omega
   unfold Qx
   rw [dif_neg hne]
   have hlt:(⟨t,by omega⟩:Fin (S.card+1+m))< ⟨t+1,hjv⟩:=by
    show t< t+1; omega
   have hst:(Qk l m S ⟨t,by omega⟩).val< (Qk l m S ⟨t+1,hjv⟩).val :=
    (Qk l m S).strictMono hlt
   have hsub:t+1-1=t:=by omega
   simp only [hsub]
   omega
private lemma Qcr (l m:ℕ) (S:Finset (Fin l)) :
 ∑ j:Fin (S.card+1+m),Qx l m S j=l+1+m:=by
 have hS_le:S.card≤ l:=by simpa using Finset.card_le_univ S
 let last:Fin (S.card+1+m):=⟨S.card+m,by omega⟩
 have hpref:=Q4 l m S last
 have hlast_val:(Qk l m S last).val=l+m:=by
  have:=Qdg l m S last (by dsimp [last]; omega)
  dsimp only [last] at this ⊢
  omega
 have hall:insert last (Finset.univ.filter (fun j:Fin (S.card+1+m)=>j< last)) =
  Finset.univ:=by
  ext j
  simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,
   Fin.lt_def,last,Fin.val_mk,iff_true]
  have:=j.isLt
  omega
 have hnot:last∉Finset.univ.filter (fun j:Fin (S.card+1+m)=>j< last):=by simp
 have hsum:∑ j:Fin (S.card+1+m),Qx l m S j =
  Ql (Qx l m S) last+Qx l m S last:=by
  rw [←hall,Finset.sum_insert hnot,add_comm]
  rfl
 rw [hsum,hpref,hlast_val]
 omega
private lemma Qdy (l m:ℕ) (S:Finset (Fin l)) (j:Fin (S.card+1+m)) :
 (Qo (Qx l m S) ⟨j,⟨Qx l m S j-1,by
   have:=Qr l m S j; omega⟩⟩).val=(Qk l m S j).val:=by
 change Ql (Qx l m S) j+(Qx l m S j-1)=(Qk l m S j).val
 have h1:=Q4 l m S j
 have h2:=Qr l m S j
 omega
private lemma Qi3 :
 ∀ a : Fin 4,(ha:a.val+1< 4) →
   (![2,1,4,3]:Fin 4→ ℕ) a< (![2,1,4,3]:Fin 4→ ℕ) ⟨a.val+1,ha⟩ →
   ∃ c:Fin 4,(![2,1,4,3]:Fin 4→ ℕ) a< (![2,1,4,3]:Fin 4→ ℕ) c ∧
     (![2,1,4,3]:Fin 4→ ℕ) c< (![2,1,4,3]:Fin 4→ ℕ) ⟨a.val+1,ha⟩:=by
 decide
private lemma Qib :
 ∀ a : Fin 6,(ha:a.val+1< 6) →
   (![4,1,5,2,6,3]:Fin 6→ ℕ) a< (![4,1,5,2,6,3]:Fin 6→ ℕ) ⟨a.val+1,ha⟩ →
   ∃ c:Fin 6,(![4,1,5,2,6,3]:Fin 6→ ℕ) a< (![4,1,5,2,6,3]:Fin 6→ ℕ) c ∧
     (![4,1,5,2,6,3]:Fin 6→ ℕ) c< (![4,1,5,2,6,3]:Fin 6→ ℕ) ⟨a.val+1,ha⟩:=by
 decide
private lemma Ql3 {N r:ℕ} (sz:Fin N→ ℕ) (q:Equiv.Perm (Fin N))
 (pat:Fin r→ ℕ)
 (hpat:∀ a:Fin r,(ha:a.val+1< r)→ pat a< pat ⟨a.val+1,ha⟩ →
   ∃ c:Fin r,pat a< pat c∧pat c< pat ⟨a.val+1,ha⟩)
 (hq:AvoidsPattern q pat) :
 let ePos:=Qo (fun i=>sz (q i))
 let Qk:=Qo sz
 let hsum:(∑ i:Fin N,sz (q i)) =∑j:Fin N,sz j :=
  Equiv.sum_comp q sz
 let p:Equiv.Perm (Fin (∑ j:Fin N,sz j)) :=
  (finCongr hsum.symm).trans
    (ePos.symm.trans ((Equiv.sigmaCongr q (fun _=>Equiv.refl _)).trans Qk))
 AvoidsPattern p pat:=by
 intro ePos Qk hsum p
 rintro ⟨pos,hpos⟩
 let blk:Fin r→ Σ i:Fin N,Fin (sz (q i)):=fun a =>
  ePos.symm (finCongr hsum.symm (pos a))
 have hbe:∀ t:Fin r,ePos (blk t)=finCongr hsum.symm (pos t):=fun t =>
  ePos.apply_symm_apply _
 have hp_eq:∀ a:Fin r,p (pos a)=Qk ⟨q (blk a).1,(blk a).2⟩:=fun a=>rfl
 have hblk_lt:∀ a b:Fin r,a< b→ Qie (blk a) (blk b):=by
  intro a b hab
  rw [←Qbj]
  change ePos (blk a)< ePos (blk b)
  rw [hbe a,hbe b]
  exact pos.strictMono hab
 have hfst_strict:StrictMono (fun a:Fin r=>(blk a).1):=by
  intro a b hab
  have hle:(blk a).1≤ (blk b).1:=by
   rcases hblk_lt a b hab with h1 | ⟨h1,_⟩
   · exact le_of_lt h1
   · exact le_of_eq h1
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have ha_next:a.val+1< r:=by have:=b.isLt; have:a.val< b.val:=hab; omega
    let a':Fin r:=⟨a.val+1,ha_next⟩
    have haa':a< a':=by show a.val< a.val+1; omega
    have ha'b:a'≤ b:=by show a.val+1≤ b.val; have:a.val< b.val:=hab; omega
    have hfst_a':(blk a').1=(blk a).1:=by
     have h1:(blk a).1≤ (blk a').1:=by
      rcases hblk_lt a a' haa' with h | ⟨h,_⟩<;> [exact le_of_lt h; exact le_of_eq h]
     have h2:(blk a').1≤ (blk b).1:=by
      rcases lt_or_eq_of_le ha'b with hlt' | rfl
      · rcases hblk_lt a' b hlt' with h | ⟨h,_⟩<;> [exact le_of_lt h; exact le_of_eq h]
      · exact le_rfl
     exact le_antisymm (h2.trans (le_of_eq heq.symm)) h1
    have hr_lt:(blk a).2.val< (blk a').2.val:=by
     rcases hblk_lt a a' haa' with h1 | ⟨_,h2⟩
     · rw [hfst_a'] at h1; exact (lt_irrefl _ h1).elim
     · exact h2
    have hp_lt:p (pos a)< p (pos a'):=by
     rw [hp_eq,hp_eq,Qbj]
     exact Or.inr ⟨congrArg q hfst_a'.symm,hr_lt⟩
    have hpat_lt:pat a< pat a':=(hpos a a').mp hp_lt
    obtain ⟨c,hca,hca'⟩:=hpat a ha_next hpat_lt
    have hpc1:p (pos a)< p (pos c):=(hpos a c).mpr hca
    have hpc2:p (pos c)< p (pos a'):=(hpos c a').mpr hca'
    rw [hp_eq,hp_eq,Qbj] at hpc1 hpc2
    have hqc_eq:q (blk c).1=q (blk a).1:=by
     have h1:q (blk a).1≤ q (blk c).1:=by
      rcases hpc1 with h | ⟨h,_⟩<;> [exact le_of_lt h; exact le_of_eq h]
     have h2:q (blk c).1≤ q (blk a').1:=by
      rcases hpc2 with h | ⟨h,_⟩<;> [exact le_of_lt h; exact le_of_eq h]
     rw [hfst_a'] at h2
     exact le_antisymm h2 h1
    have hbc_eq:(blk c).1=(blk a).1:=q.injective hqc_eq
    have hrc1:(blk a).2.val< (blk c).2.val:=by
     rcases hpc1 with h | ⟨_,h⟩
     · dsimp only at h; rw [hqc_eq] at h; exact (lt_irrefl _ h).elim
     · exact h
    have hrc2:(blk c).2.val< (blk a').2.val:=by
     rcases hpc2 with h | ⟨_,h⟩
     · dsimp only at h; rw [hqc_eq,hfst_a'] at h; exact (lt_irrefl _ h).elim
     · exact h
    have hpos1:pos a< pos c:=by
     have h1:finCongr hsum.symm (pos a)< finCongr hsum.symm (pos c):=by
      rw [←hbe a,← hbe c]
      exact (Qbj _ _ _).mpr (Or.inr ⟨hbc_eq.symm,hrc1⟩)
     exact h1
    have hpos2:pos c< pos a':=by
     have h2:finCongr hsum.symm (pos c)< finCongr hsum.symm (pos a'):=by
      rw [←hbe c,← hbe a']
      exact (Qbj _ _ _).mpr (Or.inr ⟨hbc_eq.trans hfst_a'.symm,hrc2⟩)
     exact h2
    have hac:a< c:=pos.lt_iff_lt.mp hpos1
    have hca'':c< a':=pos.lt_iff_lt.mp hpos2
    have:a.val< c.val:=hac
    have:c.val< a.val+1:=hca''
    omega
 apply hq
 refine ⟨OrderEmbedding.ofStrictMono (fun a=>(blk a).1) hfst_strict,fun a b=>?_⟩
 change q (blk a).1< q (blk b).1↔pat a< pat b
 rw [←hpos a b,hp_eq a,hp_eq b,Qbj]
 constructor
 · intro hlt; exact Or.inl hlt
 · rintro (hlt | ⟨heq,hr⟩)
   · exact hlt
   · exfalso
     have hab:a=b:=hfst_strict.injective (q.injective heq)
     subst hab
     exact lt_irrefl _ hr
private def Qfr (l m w:ℕ) (p:Equiv.Perm (Fin (l+1+m))):Prop :=
 AvoidsPattern p ![2,1,4,3] ∧
 AvoidsPattern p ![4,1,5,2,6,3] ∧
 (∀ i:Fin (l+1+m),i.val=l+m→ (p i).val=l) ∧
 (∀ i j:Fin (l+1+m),i< j→ (p i).val< l→ (p j).val< l→ p i< p j) ∧
 (0< l→ ∀ i:Fin (l+1+m),i.val=0→ (p i).val≠0) ∧
 w≤ l+1+m ∧
 (∀ i j:Fin (l+1+m),i< j→ j.val< w→ p i< p j)
private def Qe5 (k m w:ℕ) (q:Equiv.Perm (Fin (k+1+m))):Prop :=
 AvoidsPattern q ![2,1,4,3] ∧
 AvoidsPattern q ![4,1,5,2,6,3] ∧
 (∀ i:Fin (k+1+m),i.val=k+m→ (q i).val=k) ∧
 (∀ i j:Fin (k+1+m),i< j→ (q i).val< k→ (q j).val< k→ q i< q j) ∧
 (∀ i j:Fin (k+1+m),j.val=i.val+1→ (q i).val< k→ k≤ (q j).val) ∧
 (∀ i:Fin (k+1+m),i.val=0→ k≤ (q i).val) ∧
 (∀ i:Fin (k+1+m),i.val+2=k+1+m→ k≤ (q i).val) ∧
 w≤ k+1+m ∧
 (∀ i j:Fin (k+1+m),i< j→ j.val< w→ q i< q j)
private lemma Qf0 {l m w:ℕ} (hm:1≤ m) {p:Equiv.Perm (Fin (l+1+m))}
 (hp:Qfr l m w p):l< (p ⟨0,by omega⟩).val:=by
 obtain ⟨_,_,hlast,hlows,hzero,_,_⟩:=hp
 have hne_l:(p ⟨0,by omega⟩).val≠l:=by
  intro heq
  have h1:p ⟨0,by omega⟩=p ⟨l+m,by omega⟩:=by
   apply Fin.ext
   rw [heq,hlast ⟨l+m,by omega⟩ rfl]
  have h2:=congrArg Fin.val (p.injective h1)
  dsimp at h2
  omega
 by_contra hle
 push Not at hle
 have hlt:(p ⟨0,by omega⟩).val< l:=by omega
 have hl0:0< l:=by omega
 have hne0:(p ⟨0,by omega⟩).val≠0:=hzero hl0 ⟨0,by omega⟩ rfl
 let j:=p.symm ⟨0,by omega⟩
 have hpj:p j=⟨0,by omega⟩:=p.apply_symm_apply _
 have hj_pos:(⟨0,by omega⟩:Fin (l+1+m))< j:=by
  show 0< j.val
  by_contra hj0
  have hj_eq:j=⟨0,by omega⟩:=Fin.ext (by dsimp only; omega)
  rw [hj_eq] at hpj
  exact hne0 (congrArg Fin.val hpj)
 have hcmp:=hlows ⟨0,by omega⟩ j hj_pos hlt (by rw [hpj]; exact hl0)
 rw [hpj] at hcmp
 have:(p ⟨0,by omega⟩).val< 0:=hcmp
 omega
private lemma Qfl {l m w:ℕ} (hm:1≤ m) {p:Equiv.Perm (Fin (l+1+m))}
 (hp:Qfr l m w p) (j:Fin (l+1+m)) (hjw:j.val< w):l< (p j).val:=by
 have h0:=Qf0 hm hp
 by_cases hj0:j.val=0
 · have:j=⟨0,by omega⟩:=Fin.ext hj0
   rw [this]; exact h0
 · have hlt:(⟨0,by omega⟩:Fin (l+1+m))< j:=by show 0< j.val; omega
   have hcmp:=hp.2.2.2.2.2.2 ⟨0,by omega⟩ j hlt hjw
   have:(p ⟨0,by omega⟩).val< (p j).val:=hcmp
   omega
private lemma Qfu {l m w:ℕ} (hm:1≤ m) {p:Equiv.Perm (Fin (l+1+m))}
 (hp:Qfr l m w p):w≤ m:=by
 have hsub:(Finset.univ.filter (fun j:Fin (l+1+m)=>j.val< w)).image p ⊆
  Finset.univ.filter (fun v:Fin (l+1+m)=>l< v.val):=by
  intro v hv
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hv ⊢
  rcases hv with ⟨j,hjw,rfl⟩
  exact Qfl hm hp j hjw
 have hcard:=Finset.card_le_card hsub
 rw [Finset.card_image_of_injective _ p.injective] at hcard
 have h1:(Finset.univ.filter (fun j:Fin (l+1+m)=>j.val< w)).card=w:=by
  have himg:(Finset.univ.filter (fun j:Fin (l+1+m)=>j.val< w)).image Fin.val =
   Finset.range w:=by
   ext x
   simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
   constructor
   · rintro ⟨j,hj,rfl⟩; exact hj
   · intro hx; exact ⟨⟨x,by have:=hp.2.2.2.2.2.1; omega⟩,hx,rfl⟩
  rw [←Finset.card_image_of_injective _ Fin.val_injective,himg,Finset.card_range]
 have h2:(Finset.univ.filter (fun v:Fin (l+1+m)=>l< v.val)).card=m:=by
  have himg:(Finset.univ.filter (fun v:Fin (l+1+m)=>l< v.val)).image Fin.val =
   Finset.Ico (l+1) (l+1+m):=by
   ext x
   simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico]
   constructor
   · rintro ⟨v,hv,rfl⟩; exact ⟨by omega,v.isLt⟩
   · intro hx; exact ⟨⟨x,hx.2⟩,by dsimp; omega,rfl⟩
  rw [←Finset.card_image_of_injective _ Fin.val_injective,himg,Nat.card_Ico]
  omega
 omega
private lemma Qge {l m w:ℕ} {p:Equiv.Perm (Fin (l+1+m))}
 (hp:Qfr l m w p) {i j:Fin (l+1+m)} (hij:i< j)
 (hi:(p i).val≤ l) (hj:(p j).val≤ l):p i< p j:=by
 by_cases hjl:(p j).val< l
 · by_cases hil:(p i).val< l
   · exact hp.2.2.2.1 i j hij hil hjl
   · exfalso
     have hpeq:(p i).val=l:=by omega
     have hlast:p ⟨l+m,by omega⟩=⟨l,by omega⟩:=Fin.ext (hp.2.2.1 ⟨l+m,by omega⟩ rfl)
     have hieq:i=⟨l+m,by omega⟩:=p.injective (Fin.ext (by rw [hpeq,hlast]))
     have:i.val< j.val:=hij
     rw [hieq] at this
     dsimp only at this
     have:=j.isLt
     omega
 · have hjeq:(p j).val=l:=by omega
   have hne:p i≠p j:=fun h=>ne_of_lt hij (p.injective h)
   have hvne:(p i).val≠(p j).val:=fun h=>hne (Fin.ext h)
   show (p i).val< (p j).val
   omega
private lemma Qe2 {l m w:ℕ} {p:Equiv.Perm (Fin (l+1+m))}
 (hp:Qfr l m w p) {u v:Fin (l+1+m)} (huv:u< v)
 (hv:v.val≤ l):p.symm u< p.symm v:=by
 by_contra hge
 push Not at hge
 rcases lt_or_eq_of_le hge with hlt | heq
 · have hcmp:=Qge hp hlt (by simp; exact hv) (by simp; have:u.val< v.val:=huv; omega)
   simp at hcmp
   exact not_lt_of_gt huv hcmp
 · exact ne_of_lt huv (p.symm.injective heq.symm)
private def Qb8 {l m:ℕ} (p:Equiv.Perm (Fin (l+1+m))):Finset (Fin l) :=
 Finset.univ.filter (fun v:Fin l =>
  ∃ h:(p.symm ⟨v.val,by have:=v.isLt; omega⟩).val+1< l+1+m,
    l< (p ⟨(p.symm ⟨v.val,by have:=v.isLt; omega⟩).val+1,h⟩).val)
private noncomputable def Qco {l m:ℕ} (p:Equiv.Perm (Fin (l+1+m))) :
 Equiv.Perm (Fin ((Qb8 p).card+1+m)):=by
 let S:=Qb8 p
 let kv:=Qy l m S
 let kp:Finset (Fin (l+1+m)):=kv.map p.symm.toEmbedding
 have hkp_card:kp.card=S.card+1+m:=by
  rw [Finset.card_map,Qcy]
 let ep:Fin (S.card+1+m) ↪o Fin (l+1+m):=kp.orderEmbOfFin hkp_card
 let ev:Fin (S.card+1+m) ↪o Fin (l+1+m):=Qk l m S
 have hmem:∀ i:Fin (S.card+1+m),p (ep i)∈Set.range ev:=by
  intro i
  rw [Qc4]
  have h1:ep i∈kp:=Finset.orderEmbOfFin_mem kp hkp_card i
  simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply] at h1
  rcases h1 with ⟨v,hv,heq⟩
  rw [←heq,Equiv.apply_symm_apply]
  exact hv
 let f:Fin (S.card+1+m)→ Fin (S.card+1+m):=fun i=>Classical.choose (hmem i)
 have hf_spec:∀ i,ev (f i)=p (ep i):=fun i=>Classical.choose_spec (hmem i)
 have hf_inj:Function.Injective f:=fun i j hij=>by
  apply ep.injective
  apply p.injective
  rw [←hf_spec i,← hf_spec j,hij]
 exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
private lemma Qe7 {l m:ℕ} (p:Equiv.Perm (Fin (l+1+m))) :
 let S:=Qb8 p
 let kp:Finset (Fin (l+1+m)):=(Qy l m S).map p.symm.toEmbedding
 let hkp:kp.card=S.card+1+m:=by rw [Finset.card_map,Qcy]
 let ep:Fin (S.card+1+m) ↪o Fin (l+1+m):=kp.orderEmbOfFin hkp
 ∀ i:Fin (S.card+1+m),Qk l m S (Qco p i)=p (ep i):=by
 intro S kp hkp ep i
 unfold Qco
 dsimp only [Equiv.ofBijective_apply]
 have hmem:p (ep i)∈Set.range (Qk l m S):=by
  rw [Qc4]
  have h1:ep i∈kp:=Finset.orderEmbOfFin_mem kp hkp i
  simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply] at h1
  rcases h1 with ⟨v,hv,heq⟩
  rw [←heq,Equiv.apply_symm_apply]
  exact hv
 exact Classical.choose_spec hmem
private lemma Qjp {l m w:ℕ} (hm:1≤ m) {p:Equiv.Perm (Fin (l+1+m))}
 (hp:Qfr l m w p):Qe5 (Qb8 p).card m w (Qco p):=by
 let S:=Qb8 p
 let k:=S.card
 let kp:Finset (Fin (l+1+m)):=(Qy l m S).map p.symm.toEmbedding
 have hkp:kp.card=k+1+m:=by rw [Finset.card_map,Qcy]
 let ep:Fin (k+1+m) ↪o Fin (l+1+m):=kp.orderEmbOfFin hkp
 let ev:Fin (k+1+m) ↪o Fin (l+1+m):=Qk l m S
 let q:Equiv.Perm (Fin (k+1+m)):=Qco p
 change Qe5 k m w q
 have hspec:∀ i,ev (q i)=p (ep i):=Qe7 p
 have hep_mem:∀ i,p (ep i)∈Qy l m S:=fun i=>by
  rw [←hspec i]; exact Qg7 l m S (q i)
 have hep_range:Set.range ep=(kp:Set (Fin (l+1+m))) :=
  Finset.range_orderEmbOfFin kp hkp
 have hlast_p:ep ⟨k+m,by omega⟩=⟨l+m,by omega⟩:=by
  have hmem_last:(⟨l+m,by omega⟩:Fin (l+1+m))∈kp:=by
   simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply]
   refine ⟨⟨l,by omega⟩,?_,?_⟩
   · simp [Qy]
   · apply p.injective
     rw [Equiv.apply_symm_apply]
     exact Fin.ext (hp.2.2.1 ⟨l+m,by omega⟩ rfl).symm
  have hle1:(ep ⟨k+m,by omega⟩).val≤ l+m:=by have:=(ep ⟨k+m,by omega⟩).isLt; omega
  have hr:(⟨l+m,by omega⟩:Fin (l+1+m))∈Set.range ep:=by rw [hep_range]; exact hmem_last
  obtain ⟨j,hj⟩:=hr
  have hle2:j≤ ⟨k+m,by omega⟩:=by show j.val≤ k+m; have:=j.isLt; omega
  have hle3:(⟨l+m,by omega⟩:Fin (l+1+m))≤ ep ⟨k+m,by omega⟩:=hj ▸ ep.monotone hle2
  exact Fin.ext (le_antisymm hle1 hle3)
 have hzero_p:ep ⟨0,by omega⟩=⟨0,by omega⟩:=by
  have h0gt:=Qf0 hm hp
  have hmem0:(⟨0,by omega⟩:Fin (l+1+m))∈kp:=by
   simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply]
   refine ⟨p ⟨0,by omega⟩,?_,Equiv.symm_apply_apply p _⟩
   simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
   exact Or.inr (le_of_lt h0gt)
  have hr:(⟨0,by omega⟩:Fin (l+1+m))∈Set.range ep:=by rw [hep_range]; exact hmem0
  obtain ⟨j,hj⟩:=hr
  have hle:(⟨0,by omega⟩:Fin (k+1+m))≤ j:=Fin.zero_le j
  have hle':ep ⟨0,by omega⟩≤ ⟨0,by omega⟩:=hj ▸ ep.monotone hle
  exact Fin.ext (Nat.eq_zero_of_le_zero hle')
 have havoid:∀ {r:ℕ} (pat:Fin r→ ℕ),AvoidsPattern p pat→ AvoidsPattern q pat:=by
  intro r pat hpav
  rintro ⟨pos,hpos⟩
  apply hpav
  refine ⟨pos.trans ep,fun a b=>?_⟩
  have hpt:∀ x,(pos.trans ep) x=ep (pos x):=fun _=>rfl
  rw [hpt a,hpt b,← hspec,← hspec,ev.lt_iff_lt]
  exact hpos a b
 refine ⟨havoid _ hp.1,havoid _ hp.2.1,?_,?_,?_,?_,?_,?_,?_⟩
 ·
  intro i hi
  have hieq:i=⟨k+m,by omega⟩:=Fin.ext hi
  rw [hieq]
  rw [←Qdx l m S (q ⟨k+m,by omega⟩)]
  change (ev (q ⟨k+m,by omega⟩)).val=l
  rw [hspec,hlast_p]
  exact hp.2.2.1 ⟨l+m,by omega⟩ rfl
 ·
  intro i j hij hqi hqj
  rw [←ev.lt_iff_lt,hspec,hspec]
  have hpi:(p (ep i)).val< l:=by
   rw [←hspec]; exact (Qb9 l m S (q i)).mpr hqi
  have hpj:(p (ep j)).val< l:=by
   rw [←hspec]; exact (Qb9 l m S (q j)).mpr hqj
  exact hp.2.2.2.1 (ep i) (ep j) (ep.strictMono hij) hpi hpj
 ·
  intro i j hj hqi
  have hpi_lt:(p (ep i)).val< l:=by
   rw [←hspec]; exact (Qb9 l m S (q i)).mpr hqi
  have hpi_S:(⟨(p (ep i)).val,hpi_lt⟩:Fin l)∈S:=by
   have hm1:=hep_mem i
   simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and] at hm1
   rcases hm1 with ⟨_,hS⟩ | hge
   · exact hS
   · omega
  simp only [S,Qb8,Finset.mem_filter,Finset.mem_univ,true_and] at hpi_S
  obtain ⟨hnext_lt,hnext_gt⟩:=hpi_S
  have hsym:p.symm ⟨(p (ep i)).val,by omega⟩=ep i:=by
   have:(⟨(p (ep i)).val,by omega⟩:Fin (l+1+m))=p (ep i):=Fin.ext rfl
   rw [this,Equiv.symm_apply_apply]
  have hnext_lt':(ep i).val+1< l+1+m:=by rw [←hsym]; exact hnext_lt
  have hnext_gt':l< (p ⟨(ep i).val+1,hnext_lt'⟩).val:=by
   convert hnext_gt using 2
   exact Fin.ext (by simp [hsym])
  have hnext_mem:(⟨(ep i).val+1,hnext_lt'⟩:Fin (l+1+m))∈kp:=by
   simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply]
   refine ⟨p ⟨(ep i).val+1,hnext_lt'⟩,?_,Equiv.symm_apply_apply p _⟩
   simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
   exact Or.inr (le_of_lt hnext_gt')
  have hr:(⟨(ep i).val+1,hnext_lt'⟩:Fin (l+1+m))∈Set.range ep:=by
   rw [hep_range]; exact hnext_mem
  obtain ⟨j',hj'⟩:=hr
  have hij':i< j':=by
   rw [←ep.lt_iff_lt,hj']
   show (ep i).val< (ep i).val+1
   omega
  have hj_le:j≤ j':=by
   show j.val≤ j'.val
   have:i.val< j'.val:=hij'
   omega
  have hj'_le:j'≤ j:=by
   by_contra hlt
   push Not at hlt
   have he1:ep i< ep j:=ep.strictMono (by show i.val< j.val; omega)
   have he2:ep j< ep j':=ep.strictMono hlt
   rw [hj'] at he2
   have:(ep i).val< (ep j).val:=he1
   have:(ep j).val< (ep i).val+1:=he2
   omega
  have hjeq:j=j':=le_antisymm hj_le hj'_le
  have hgt:k< (q j).val:=by
   rw [←Qc9 l m S (q j)]
   change l< (ev (q j)).val
   rw [hspec,hjeq,hj']
   exact hnext_gt'
  omega
 ·
  intro i hi
  have hi0:i=⟨0,by omega⟩:=Fin.ext hi
  rw [hi0]
  have hgt:k< (q ⟨0,by omega⟩).val:=by
   rw [←Qc9 l m S (q ⟨0,by omega⟩)]
   change l< (ev (q ⟨0,by omega⟩)).val
   rw [hspec,hzero_p]
   exact Qf0 hm hp
  omega
 ·
  intro i hi
  by_contra hlt
  push Not at hlt
  have hpi_lt:(p (ep i)).val< l:=by
   rw [←hspec]; exact (Qb9 l m S (q i)).mpr hlt
  have hpi_S:(⟨(p (ep i)).val,hpi_lt⟩:Fin l)∈S:=by
   have hm1:=hep_mem i
   simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and] at hm1
   rcases hm1 with ⟨_,hS⟩ | hge
   · exact hS
   · omega
  simp only [S,Qb8,Finset.mem_filter,Finset.mem_univ,true_and] at hpi_S
  obtain ⟨hnext_lt,hnext_gt⟩:=hpi_S
  have hsym:p.symm ⟨(p (ep i)).val,by omega⟩=ep i:=by
   have:(⟨(p (ep i)).val,by omega⟩:Fin (l+1+m))=p (ep i):=Fin.ext rfl
   rw [this,Equiv.symm_apply_apply]
  have hnext_lt':(ep i).val+1< l+1+m:=by rw [←hsym]; exact hnext_lt
  have hnext_gt':l< (p ⟨(ep i).val+1,hnext_lt'⟩).val:=by
   convert hnext_gt using 2
   exact Fin.ext (by simp [hsym])
  have hnext_mem:(⟨(ep i).val+1,hnext_lt'⟩:Fin (l+1+m))∈kp:=by
   simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply]
   refine ⟨p ⟨(ep i).val+1,hnext_lt'⟩,?_,Equiv.symm_apply_apply p _⟩
   simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
   exact Or.inr (le_of_lt hnext_gt')
  have hr:(⟨(ep i).val+1,hnext_lt'⟩:Fin (l+1+m))∈Set.range ep:=by
   rw [hep_range]; exact hnext_mem
  obtain ⟨j',hj'⟩:=hr
  have hij':i< j':=by
   rw [←ep.lt_iff_lt,hj']
   show (ep i).val< (ep i).val+1; omega
  have hj'_last:j'=⟨k+m,by omega⟩:=by
   apply Fin.ext; dsimp; have:i.val< j'.val:=hij'; have:=j'.isLt; omega
  rw [hj'_last,hlast_p] at hj'
  have h1:=congrArg p hj'
  have h2:(p ⟨l+m,by omega⟩).val=l:=hp.2.2.1 ⟨l+m,by omega⟩ rfl
  rw [h1] at h2
  omega
 ·
  have hwm:=Qfu hm hp
  omega
 ·
  intro i j hij hjw
  have hwm:=Qfu hm hp
  have hep_prefix:∀ t:Fin (k+1+m),t.val< w→ (ep t).val=t.val:=by
   intro t htw
   have hcard_lt:(kp.filter (fun x=>x.val< t.val)).card=t.val:=by
    have hsub:kp.filter (fun x=>x.val< t.val) =
     Finset.univ.filter (fun x:Fin (l+1+m)=>x.val< t.val):=by
     ext x
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
     intro hxt
     have hxw:x.val< w:=lt_trans hxt htw
     have hpgt:=Qfl hm hp x hxw
     simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply]
     refine ⟨p x,?_,Equiv.symm_apply_apply p x⟩
     simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
     exact Or.inr (le_of_lt hpgt)
    rw [hsub]
    have himg:(Finset.univ.filter (fun x:Fin (l+1+m)=>x.val< t.val)).image Fin.val =
     Finset.range t.val:=by
     ext y
     simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
     constructor
     · rintro ⟨x,hx,rfl⟩; exact hx
     · intro hy; exact ⟨⟨y,by omega⟩,hy,rfl⟩
    rw [←Finset.card_image_of_injective _ Fin.val_injective,himg,Finset.card_range]
   have ht_mem:(⟨t.val,by omega⟩:Fin (l+1+m))∈kp:=by
    have hpgt:=Qfl hm hp ⟨t.val,by omega⟩ htw
    simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply]
    refine ⟨p ⟨t.val,by omega⟩,?_,Equiv.symm_apply_apply p _⟩
    simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Or.inr (le_of_lt hpgt)
   have hr:(⟨t.val,by omega⟩:Fin (l+1+m))∈Set.range ep:=by rw [hep_range]; exact ht_mem
   obtain ⟨s,hs⟩:=hr
   have hs_eq:s=t:=by
    apply Fin.ext
    have h1:(kp.filter (fun x=>x< ep s)).card=s.val:=by
     have hbij:(kp.filter (fun x=>x< ep s)).card =
      ((Finset.univ:Finset (Fin (k+1+m))).filter (fun u=>u< s)).card:=by
      refine Finset.card_bij (fun x hx=>?_) ?_ ?_ ?_
      · have hm:x∈Set.range ep:=by rw [hep_range]; exact (Finset.mem_filter.mp hx).1
        exact Classical.choose hm
      · intro x hx
        have hm:x∈Set.range ep:=by rw [hep_range]; exact (Finset.mem_filter.mp hx).1
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
        rw [←ep.lt_iff_lt,Classical.choose_spec hm]
        exact hx.2
      · intro x₁ hx₁ x₂ hx₂ heq
        have hm₁:x₁∈Set.range ep:=by rw [hep_range]; exact (Finset.mem_filter.mp hx₁).1
        have hm₂:x₂∈Set.range ep:=by rw [hep_range]; exact (Finset.mem_filter.mp hx₂).1
        rw [←Classical.choose_spec hm₁,← Classical.choose_spec hm₂,heq]
      · intro u hu
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
        refine ⟨ep u,Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem kp hkp u,ep.strictMono hu⟩,?_⟩
        have hm:ep u∈Set.range ep:=⟨u,rfl⟩
        exact ep.injective (Classical.choose_spec hm)
     rw [hbij]
     have himg:((Finset.univ:Finset (Fin (k+1+m))).filter (fun u=>u< s)).image Fin.val =
      Finset.range s.val:=by
      ext y
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,
       Finset.mem_range]
      constructor
      · rintro ⟨u,hu,rfl⟩; exact hu
      · intro hy; exact ⟨⟨y,by omega⟩,hy,rfl⟩
     rw [←Finset.card_image_of_injective _ Fin.val_injective,himg,Finset.card_range]
    rw [hs] at h1
    have h2:kp.filter (fun x=>x< (⟨t.val,by omega⟩:Fin (l+1+m))) =
     kp.filter (fun x=>x.val< t.val):=by ext x; simp [Fin.lt_def]
    rw [h2,hcard_lt] at h1
    exact h1.symm
   rw [hs_eq] at hs
   exact congrArg Fin.val hs
  rw [←ev.lt_iff_lt,hspec,hspec]
  have hj_eq:=hep_prefix j hjw
  exact hp.2.2.2.2.2.2 (ep i) (ep j) (ep.strictMono hij) (by omega)
private noncomputable def Qbu {l m:ℕ} (S:Finset (Fin l))
 (q:Equiv.Perm (Fin (S.card+1+m))):Equiv.Perm (Fin (l+1+m)) :=
 let sz:=Qx l m S
 let hsum1:(∑ i:Fin (S.card+1+m),sz (q i))=l+1+m :=
  (Equiv.sum_comp q sz).trans (Qcr l m S)
 let hsum2:(∑ j:Fin (S.card+1+m),sz j)=l+1+m :=
  Qcr l m S
 let ePos:(Σ i:Fin (S.card+1+m),Fin (sz (q i))) ≃ Fin (l+1+m) :=
  (Qo (fun i=>sz (q i))).trans (finCongr hsum1)
 let eValB:(Σ j:Fin (S.card+1+m),Fin (sz j)) ≃ Fin (l+1+m) :=
  (Qo sz).trans (finCongr hsum2)
 ePos.symm.trans ((Equiv.sigmaCongr q (fun _=>Equiv.refl _)).trans eValB)
private lemma Qdr {l m:ℕ} (S:Finset (Fin l))
 (q:Equiv.Perm (Fin (S.card+1+m)))
 (i:Fin (S.card+1+m)) (r:Fin (Qx l m S (q i))) :
 Qbu S q
  (((Qo (fun t=>Qx l m S (q t))).trans
    (finCongr ((Equiv.sum_comp q (Qx l m S)).trans (Qcr l m S)))) ⟨i,r⟩) =
  ((Qo (Qx l m S)).trans (finCongr (Qcr l m S))) ⟨q i,r⟩:=by
 dsimp only [Qbu]
 simp only [Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
 rfl
private lemma Qjo {l m w:ℕ} (hm:1≤ m) (S:Finset (Fin l))
 {q:Equiv.Perm (Fin (S.card+1+m))} (hq:Qe5 S.card m w q) :
 Qfr l m w (Qbu S q):=by
 let k:=S.card
 let sz:=Qx l m S
 have hsum_eq:(∑ i:Fin (k+1+m),sz (q i)) =∑j:Fin (k+1+m),sz j :=
  Equiv.sum_comp q sz
 have hsum2:(∑ j:Fin (k+1+m),sz j)=l+1+m:=Qcr l m S
 let ePos:(Σ i:Fin (k+1+m),Fin (sz (q i))) ≃ Fin (l+1+m) :=
  (Qo (fun i=>sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
 let eValB:(Σ j:Fin (k+1+m),Fin (sz j)) ≃ Fin (l+1+m) :=
  (Qo sz).trans (finCongr hsum2)
 let p:=Qbu S q
 have hp_apply:∀ (i:Fin (k+1+m)) (r:Fin (sz (q i))),
  p (ePos ⟨i,r⟩)=eValB ⟨q i,r⟩:=fun i r=>Qdr S q i r
 have heValB_val:∀ (j:Fin (k+1+m)) (r:Fin (sz j)),
  (eValB ⟨j,r⟩).val=Ql sz j+r.val:=fun _ _=>rfl
 have hePos_val:∀ (i:Fin (k+1+m)) (r:Fin (sz (q i))),
  (ePos ⟨i,r⟩).val=Ql (fun t=>sz (q t)) i+r.val:=fun _ _=>rfl
 have heValB_lt_iff:∀ x y,eValB x< eValB y↔Qie x y:=fun x y=>by
  show Qo sz x< Qo sz y↔Qie x y
  exact Qbj sz x y
 have hePos_lt_iff:∀ x y,ePos x< ePos y↔Qie x y:=fun x y=>by
  show Qo (fun t=>sz (q t)) x< Qo (fun t=>sz (q t)) y↔Qie x y
  exact Qbj (fun t=>sz (q t)) x y
 have hval_lt_l:∀ (j:Fin (k+1+m)) (r:Fin (sz j)),
  (eValB ⟨j,r⟩).val< l→ j.val≤ k:=by
  intro j r hlt
  by_contra hgt
  push Not at hgt
  have hk_gt:(Qk l m S j).val> l:=(Qc9 l m S j).mpr hgt
  have hsz1:sz j=1:=Qda l m S j hgt
  have hr0:r.val=0:=by have:=r.isLt; omega
  have hpref:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
  rw [heValB_val] at hlt
  omega
 have hval_ge_l_of_gt:∀ (j:Fin (k+1+m)) (r:Fin (sz j)),
  k< j.val→ l< (eValB ⟨j,r⟩).val:=by
  intro j r hj
  have hk_gt:l< (Qk l m S j).val:=(Qc9 l m S j).mpr hj
  have hsz1:sz j=1:=Qda l m S j hj
  have hr0:r.val=0:=by have:=r.isLt; omega
  have hpref:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
  rw [heValB_val]
  omega
 have havoid_pat:∀ {r:ℕ} (pat:Fin r→ ℕ),
  (∀ a:Fin r,(ha:a.val+1< r)→ pat a< pat ⟨a.val+1,ha⟩ →
    ∃ c:Fin r,pat a< pat c∧pat c< pat ⟨a.val+1,ha⟩) →
  AvoidsPattern q pat→ AvoidsPattern p pat:=by
  intro r pat hpat hqav
  have hraw:=Ql3 sz q pat hpat hqav
  rintro ⟨pos,hpos⟩
  apply hraw
  let fc:Fin (l+1+m) ≃o Fin (∑ j:Fin (k+1+m),sz j) :=
   { toEquiv:=finCongr hsum2.symm
     map_rel_iff':=Iff.rfl }
  refine ⟨pos.trans fc.toOrderEmbedding,fun a b=>?_⟩
  have hfc:∀ x:Fin (l+1+m),
   ((finCongr hsum_eq.symm).trans
     ((Qo (fun i=>sz (q i))).symm.trans
       ((Equiv.sigmaCongr q (fun _=>Equiv.refl _)).trans (Qo sz))))
     (fc x)=fc (p x):=by
   intro x
   obtain ⟨⟨i,r⟩,rfl⟩:=ePos.surjective x
   rw [hp_apply]
   have harg:finCongr hsum_eq.symm (fc (ePos ⟨i,r⟩)) =
    Qo (fun t=>sz (q t)) ⟨i,r⟩:=Fin.ext rfl
   simp only [Equiv.trans_apply]
   rw [harg,Equiv.symm_apply_apply]
   exact Fin.ext rfl
  have hpt:∀ x,(pos.trans fc.toOrderEmbedding) x=fc (pos x):=fun _=>rfl
  rw [hpt a,hpt b,hfc (pos a),hfc (pos b),fc.lt_iff_lt]
  exact hpos a b
 have hq0_gt:k< (q ⟨0,by omega⟩).val:=by
  have hge:=hq.2.2.2.2.2.1 ⟨0,by omega⟩ rfl
  have hne:(q ⟨0,by omega⟩).val≠k:=by
   intro heq
   have h1:q ⟨0,by omega⟩=q ⟨k+m,by omega⟩ :=
    Fin.ext (by rw [heq,hq.2.2.1 ⟨k+m,by omega⟩ rfl])
   have h2:=congrArg Fin.val (q.injective h1)
   dsimp at h2; omega
  omega
 refine ⟨havoid_pat _ Qi3 hq.1,havoid_pat _ Qib hq.2.1,
  ?_,?_,?_,?_,?_⟩
 ·
  intro i hi
  let ilast:Fin (k+1+m):=⟨k+m,by omega⟩
  let rlast:Fin (sz (q ilast)):=⟨sz (q ilast)-1,by have:0< sz (q ilast):=Qr l m S (q ilast); omega⟩
  have hieq:i=ePos ⟨ilast,rlast⟩:=by
   apply Fin.ext
   rw [hi,hePos_val]
   have h1:Ql (fun t=>sz (q t)) ilast+sz (q ilast)=l+1+m:=by
    have hall:insert ilast (Finset.univ.filter (fun t:Fin (k+1+m)=>t< ilast)) =
     Finset.univ:=by
     ext t
     simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,
      Fin.lt_def,iff_true]
     change t.val=k+m∨t.val< k+m
     have:=t.isLt
     omega
    have hnot:ilast∉Finset.univ.filter (fun t:Fin (k+1+m)=>t< ilast):=by simp
    have hsum:∑ t:Fin (k+1+m),sz (q t) =
     Ql (fun t=>sz (q t)) ilast+sz (q ilast):=by
     rw [←hall,Finset.sum_insert hnot,add_comm]; rfl
    rw [←hsum,hsum_eq,hsum2]
   have h2:0< sz (q ilast):=Qr l m S (q ilast)
   have hrl:rlast.val=sz (q ilast)-1:=rfl
   rw [hrl]
   omega
  rw [hieq]
  change (p (ePos ⟨ilast,rlast⟩)).val=l
  rw [hp_apply]
  have hql:q ilast=⟨k,by omega⟩:=Fin.ext (hq.2.2.1 ilast rfl)
  have hval_last:(eValB ⟨q ilast,rlast⟩).val=(Qk l m S (q ilast)).val:=by
   rw [heValB_val]
   have h1:Ql sz (q ilast)+sz (q ilast)=(Qk l m S (q ilast)).val+1 :=
    Q4 l m S (q ilast)
   have h2:0< sz (q ilast):=Qr l m S (q ilast)
   have hrl:rlast.val=sz (q ilast)-1:=rfl
   rw [hrl]
   omega
  rw [hval_last,hql]
  exact (Qdx l m S ⟨k,by omega⟩).mpr rfl
 ·
  intro i j hij hpi hpj
  obtain ⟨⟨i₁,r₁⟩,rfl⟩:=ePos.surjective i
  obtain ⟨⟨i₂,r₂⟩,rfl⟩:=ePos.surjective j
  change (p (ePos ⟨i₁,r₁⟩)).val< l at hpi
  change (p (ePos ⟨i₂,r₂⟩)).val< l at hpj
  change p (ePos ⟨i₁,r₁⟩)< p (ePos ⟨i₂,r₂⟩)
  rw [hp_apply] at hpi
  rw [hp_apply] at hpj
  rw [hp_apply,hp_apply]
  rw [hePos_lt_iff] at hij
  rw [heValB_lt_iff]
  have hqi1:(q i₁).val≤ k:=hval_lt_l (q i₁) r₁ hpi
  have hqi2:(q i₂).val≤ k:=hval_lt_l (q i₂) r₂ hpj
  rcases hij with h1 | ⟨rfl,h2⟩
  · refine Or.inl ?_
    by_cases hq2k:(q i₂).val< k
    · by_cases hq1k:(q i₁).val< k
      · exact hq.2.2.2.1 i₁ i₂ h1 hq1k hq2k
      · exfalso
        have hq1_eq:q i₁=⟨k,by omega⟩:=Fin.ext (by change (q i₁).val=k; omega)
        have hi1_last:i₁=⟨k+m,by omega⟩:=q.injective (by rw [hq1_eq]; exact Fin.ext (hq.2.2.1 ⟨k+m,by omega⟩ rfl).symm)
        have:i₁.val< i₂.val:=h1
        rw [hi1_last] at this; change k+m< i₂.val at this; have:=i₂.isLt; omega
    · have hne:q i₁≠q i₂:=fun h=>ne_of_lt h1 (q.injective h)
      have:(q i₁).val≠(q i₂).val:=fun h=>hne (Fin.ext h)
      show (q i₁).val< (q i₂).val
      omega
  · exact Or.inr ⟨rfl,h2⟩
 ·
  intro hl0 i hi
  have hieq:i=ePos ⟨⟨0,by omega⟩,⟨0,Qr l m S _⟩⟩:=by
   apply Fin.ext
   rw [hi,hePos_val,Qgw (by omega)]
   rfl
  rw [hieq]
  change (p (ePos ⟨⟨0,by omega⟩,⟨0,Qr l m S _⟩⟩)).val≠0
  rw [hp_apply]
  have hgt:=hval_ge_l_of_gt (q ⟨0,by omega⟩) ⟨0,Qr l m S _⟩ hq0_gt
  omega
 ·
  have hS_le:S.card≤ l:=by simpa using Finset.card_le_univ S
  have:=hq.2.2.2.2.2.2.2.1
  omega
 ·
  intro i j hij hjw
  have hq_pref_gt:∀ t:Fin (k+1+m),t.val< w→ k< (q t).val:=by
   intro t htw
   by_cases ht0:t.val=0
   · have:t=⟨0,by omega⟩:=Fin.ext ht0; rw [this]; exact hq0_gt
   · have hlt:(⟨0,by omega⟩:Fin (k+1+m))< t:=by show 0< t.val; omega
     have hcmp:=hq.2.2.2.2.2.2.2.2 ⟨0,by omega⟩ t hlt htw
     have:(q ⟨0,by omega⟩).val< (q t).val:=hcmp
     omega
  have hpref_eq:∀ t:Fin (k+1+m),t.val< w →
   Ql (fun u=>sz (q u)) t=t.val:=by
   intro t htw
   unfold Ql
   have h1:∀ u∈Finset.univ.filter (fun u:Fin (k+1+m)=>u< t),sz (q u)=1:=by
    intro u hu
    have hut:u< t:=(Finset.mem_filter.mp hu).2
    have huw:u.val< w:=lt_trans hut htw
    exact Qda l m S (q u) (hq_pref_gt u huw)
   rw [Finset.sum_congr rfl h1,Finset.sum_const,smul_eq_mul,mul_one]
   have himg:(Finset.univ.filter (fun u:Fin (k+1+m)=>u< t)).image Fin.val =
    Finset.range t.val:=by
    ext y
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,
     Finset.mem_range]
    constructor
    · rintro ⟨u,hu,rfl⟩; exact hu
    · intro hy; exact ⟨⟨y,by omega⟩,hy,rfl⟩
   rw [←Finset.card_range t.val,← himg,Finset.card_image_of_injective _ Fin.val_injective]
  have hw_le:w≤ k+1+m:=hq.2.2.2.2.2.2.2.1
  have hiw:i.val< w:=lt_trans hij hjw
  let i':Fin (k+1+m):=⟨i.val,by omega⟩
  let j':Fin (k+1+m):=⟨j.val,by omega⟩
  have hieq:i=ePos ⟨i',⟨0,Qr l m S (q i')⟩⟩:=by
   apply Fin.ext; rw [hePos_val,hpref_eq i' hiw]; rfl
  have hjeq:j=ePos ⟨j',⟨0,Qr l m S (q j')⟩⟩:=by
   apply Fin.ext; rw [hePos_val,hpref_eq j' hjw]; rfl
  rw [hieq,hjeq]
  change p (ePos ⟨i',⟨0,Qr l m S (q i')⟩⟩)< p (ePos ⟨j',⟨0,Qr l m S (q j')⟩⟩)
  rw [hp_apply,hp_apply,heValB_lt_iff]
  exact Or.inl (hq.2.2.2.2.2.2.2.2 i' j' hij hjw)
private lemma Qmm {N:ℕ} {sz:Fin N→ ℕ} {i₁ i₂:Fin N}
 {r₁:Fin (sz i₁)} {r₂:Fin (sz i₂)} (hi:i₁=i₂) (hr:r₁.val=r₂.val) :
 (⟨i₁,r₁⟩:Σ i:Fin N,Fin (sz i))=⟨i₂,r₂⟩:=by
 subst hi
 congr 1
 exact Fin.ext hr
private lemma Qp2 {l m:ℕ} {S₁ S₂:Finset (Fin l)} (hS:S₁=S₂)
 (x:Fin (S₁.card+1+m)) :
 Qk l m S₂ (finCongr (by rw [hS]) x)=Qk l m S₁ x:=by
 subst hS
 rfl
private lemma Qi4 {α:Type*} [LinearOrder α] {A B:Finset α}
 (hAB:A=B) {m n:ℕ} (hA:A.card=m) (hB:B.card=n) (hmn:m=n)
 (i:Fin n) :
 A.orderEmbOfFin hA ((finCongr hmn).symm i)=B.orderEmbOfFin hB i:=by
 subst hAB
 subst hmn
 rfl
private lemma Qjm {l m w:ℕ} {S₁ S₂:Finset (Fin l)} (hS:S₁=S₂)
 {q₁:{q:Equiv.Perm (Fin (S₁.card+1+m)) // Qe5 S₁.card m w q}}
 {q₂:{q:Equiv.Perm (Fin (S₂.card+1+m)) // Qe5 S₂.card m w q}}
 (h:(finCongr (by rw [hS])).symm.trans (q₁.val.trans (finCongr (by rw [hS])))=q₂.val) :
 HEq q₁ q₂:=by
 subst hS
 apply heq_of_eq
 apply Subtype.ext
 simpa using h
private lemma Qkw {l m w:ℕ} (hm:1≤ m) (S:Finset (Fin l))
 {q:Equiv.Perm (Fin (S.card+1+m))} (hq:Qe5 S.card m w q) :
 Qb8 (Qbu S q)=S:=by
 let k:=S.card
 let sz:=Qx l m S
 have hsum_eq:(∑ i:Fin (k+1+m),sz (q i)) =∑j:Fin (k+1+m),sz j :=
  Equiv.sum_comp q sz
 have hsum2:(∑ j:Fin (k+1+m),sz j)=l+1+m:=Qcr l m S
 let ePos:(Σ i:Fin (k+1+m),Fin (sz (q i))) ≃ Fin (l+1+m) :=
  (Qo (fun i=>sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
 let eValB:(Σ j:Fin (k+1+m),Fin (sz j)) ≃ Fin (l+1+m) :=
  (Qo sz).trans (finCongr hsum2)
 let p:=Qbu S q
 have hp_apply:∀ (i:Fin (k+1+m)) (r:Fin (sz (q i))),
  p (ePos ⟨i,r⟩)=eValB ⟨q i,r⟩:=fun i r=>Qdr S q i r
 ext v
 simp only [Qb8,Finset.mem_filter,Finset.mem_univ,true_and]
 obtain ⟨⟨j,r⟩,hv_eq⟩:=eValB.surjective ⟨v.val,by omega⟩
 let i:=q.symm j
 have hqi:q i=j:=q.apply_symm_apply j
 let r':Fin (sz (q i)):=⟨r.val,by rw [hqi]; exact r.isLt⟩
 have hpsym:p.symm ⟨v.val,by omega⟩=ePos ⟨i,r'⟩:=by
  apply p.injective
  rw [Equiv.apply_symm_apply,hp_apply,← hv_eq]
  congr 1
  exact Qmm hqi.symm rfl
 have hv_lt:(eValB ⟨j,r⟩).val< l:=by rw [hv_eq]; exact v.isLt
 have hj_le_k:j.val≤ k:=by
  by_contra hgt
  push Not at hgt
  have hk_gt:l< (Qk l m S j).val:=(Qc9 l m S j).mpr hgt
  have hsz1:sz j=1:=Qda l m S j hgt
  have hr0:r.val=0:=by have:=r.isLt; omega
  have hpref:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
  have hv1:(eValB ⟨j,r⟩).val=Ql sz j+r.val:=rfl
  omega
 constructor
 · rintro ⟨hnext_lt,hnext_gt⟩
   by_cases hrend:r.val+1< sz j
   · exfalso
     have hr'_val:r'.val=r.val:=rfl
     have hr'end:r'.val+1< sz (q i):=by rw [hr'_val,hqi]; exact hrend
     have hnext_eq:(⟨(p.symm ⟨v.val,by omega⟩).val+1,hnext_lt⟩:Fin (l+1+m)) =
      ePos ⟨i,⟨r'.val+1,hr'end⟩⟩:=by
      apply Fin.ext
      change (p.symm ⟨v.val,by omega⟩).val+1=(ePos ⟨i,⟨r'.val+1,hr'end⟩⟩).val
      rw [hpsym]
      change (Ql (fun t=>sz (q t)) i+r'.val)+1 =
       Ql (fun t=>sz (q t)) i+(r'.val+1)
      omega
     rw [hnext_eq,hp_apply] at hnext_gt
     have hle_last:(eValB ⟨q i,⟨r'.val+1,hr'end⟩⟩).val≤ (Qk l m S j).val:=by
      have h1:(eValB ⟨q i,⟨r'.val+1,hr'end⟩⟩).val=Ql sz (q i)+(r'.val+1):=rfl
      rw [h1,hr'_val,hqi]
      have h2:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
      omega
     have hj_val_le:(Qk l m S j).val≤ l:=by
      rcases lt_or_eq_of_le hj_le_k with hlt | heq
      · exact le_of_lt ((Qb9 l m S j).mpr hlt)
      · exact le_of_eq ((Qdx l m S j).mpr heq)
     omega
   · have hrend_eq:r.val=sz j-1:=by have:=r.isLt; omega
     have hv_eVal:(⟨v.val,by omega⟩:Fin (l+1+m))=Qk l m S j:=by
      rw [←hv_eq]
      apply Fin.ext
      have h1:(eValB ⟨j,r⟩).val=Ql sz j+r.val:=rfl
      have h2:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
      have h3:0< sz j:=Qr l m S j
      omega
     have hmem:=Qg7 l m S j
     rw [←hv_eVal] at hmem
     simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and] at hmem
     rcases hmem with ⟨_,hS⟩ | hge
     · exact hS
     · have:=v.isLt; omega
 · intro hvS
   have hmem:(⟨v.val,by omega⟩:Fin (l+1+m))∈Qy l m S:=by
    simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Or.inl ⟨v.isLt,hvS⟩
   have hr_eVal:(⟨v.val,by omega⟩:Fin (l+1+m))∈Set.range (Qk l m S):=by
    rw [Qc4]; exact hmem
   obtain ⟨j₀,hj₀⟩:=hr_eVal
   have hj₀_eq:(⟨j,r⟩:Σ j:Fin (k+1+m),Fin (sz j)) =
    ⟨j₀,⟨sz j₀-1,by have:0< sz j₀:=Qr l m S j₀; omega⟩⟩:=by
    apply eValB.injective
    rw [hv_eq,← hj₀]
    apply Fin.ext
    exact (Qdy l m S j₀).symm
   have hjj₀:j=j₀:=congrArg Sigma.fst hj₀_eq
   have hrend:r.val=sz j-1:=by
    have h1:(eValB ⟨j,r⟩).val=Ql sz j+r.val:=rfl
    have h2:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
    have h3:0< sz j:=Qr l m S j
    have h4:(eValB ⟨j,r⟩).val=(Qk l m S j).val:=by rw [hv_eq,hjj₀,← hj₀]
    omega
   have hjk:j.val< k:=(Qb9 l m S j).mp (by rw [hjj₀,hj₀]; exact v.isLt)
   have hqi_lt:(q i).val< k:=by rw [hqi]; exact hjk
   have hi_ne_last:i.val≠k+m:=by
    intro hlast
    have:=hq.2.2.1 i hlast
    omega
   have hi_ne_pen:i.val+2≠k+1+m:=by
    intro hpen
    have:=hq.2.2.2.2.2.2.1 i hpen
    omega
   have hi_next_lt:i.val+1< k+1+m:=by have:=i.isLt; omega
   let i_next:Fin (k+1+m):=⟨i.val+1,hi_next_lt⟩
   have hqin_ge:k≤ (q i_next).val:=hq.2.2.2.2.1 i i_next rfl hqi_lt
   have hqin_ne:(q i_next).val≠k:=by
    intro heq
    have h1:q i_next=q ⟨k+m,by omega⟩ :=
     Fin.ext (by rw [heq,hq.2.2.1 ⟨k+m,by omega⟩ rfl])
    have h2:=congrArg Fin.val (q.injective h1)
    dsimp [i_next] at h2
    omega
   have hqin_gt:k< (q i_next).val:=by omega
   have hpos_next:(p.symm ⟨v.val,by omega⟩).val+1 =
    (ePos ⟨i_next,⟨0,Qr l m S (q i_next)⟩⟩).val:=by
    rw [hpsym]
    change (Ql (fun t=>sz (q t)) i+r'.val)+1 =
     Ql (fun t=>sz (q t)) i_next+0
    rw [Qfd (fun t=>sz (q t)) i hi_next_lt]
    have hpos_sz:0< sz (q i):=Qr l m S (q i)
    have hr'_eq:r'.val=sz (q i)-1:=by dsimp [r']; rw [hqi,hrend]
    omega
   have hpos_next_lt:(p.symm ⟨v.val,by omega⟩).val+1< l+1+m:=by
    rw [hpos_next]
    exact (ePos ⟨i_next,⟨0,Qr l m S (q i_next)⟩⟩).isLt
   refine ⟨hpos_next_lt,?_⟩
   have heq_pos:(⟨(p.symm ⟨v.val,by omega⟩).val+1,hpos_next_lt⟩ :
    Fin (l+1+m))=ePos ⟨i_next,⟨0,Qr l m S (q i_next)⟩⟩:=Fin.ext hpos_next
   rw [heq_pos,hp_apply]
   have hk_gt:l< (Qk l m S (q i_next)).val:=(Qc9 l m S (q i_next)).mpr hqin_gt
   have hsz1:sz (q i_next)=1:=Qda l m S (q i_next) hqin_gt
   have hpref:Ql sz (q i_next)+sz (q i_next)=(Qk l m S (q i_next)).val+1 :=
    Q4 l m S (q i_next)
   change l< Ql sz (q i_next)+0
   omega
private lemma Qk6 {l m w:ℕ} (hm:1≤ m) (S:Finset (Fin l))
 {q:Equiv.Perm (Fin (S.card+1+m))} (hq:Qe5 S.card m w q) :
 ∀ hS : Qb8 (Qbu S q)=S,
   (finCongr (by rw [hS]:(Qb8 (Qbu S q)).card+1+m=S.card+1+m)).symm.trans
     ((Qco (Qbu S q)).trans
       (finCongr (by rw [hS]:(Qb8 (Qbu S q)).card+1+m=S.card+1+m)))=q:=by
 intro hS
 let p:=Qbu S q
 let k:=S.card
 let sz:=Qx l m S
 have hsum_eq:(∑ i:Fin (k+1+m),sz (q i)) =∑j:Fin (k+1+m),sz j :=
  Equiv.sum_comp q sz
 have hsum2:(∑ j:Fin (k+1+m),sz j)=l+1+m:=Qcr l m S
 let ePos:(Σ i:Fin (k+1+m),Fin (sz (q i))) ≃ Fin (l+1+m) :=
  (Qo (fun i=>sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
 let eValB:(Σ j:Fin (k+1+m),Fin (sz j)) ≃ Fin (l+1+m) :=
  (Qo sz).trans (finCongr hsum2)
 have hp_apply:∀ (i:Fin (k+1+m)) (r:Fin (sz (q i))),
  p (ePos ⟨i,r⟩)=eValB ⟨q i,r⟩:=fun i r=>Qdr S q i r
 let kpS:Finset (Fin (l+1+m)):=(Qy l m S).map p.symm.toEmbedding
 have hkpS:kpS.card=k+1+m:=by rw [Finset.card_map,Qcy]
 let epS:Fin (k+1+m) ↪o Fin (l+1+m):=kpS.orderEmbOfFin hkpS
 let emb:Fin (k+1+m) ↪o Fin (l+1+m) :=
  OrderEmbedding.ofStrictMono
   (fun i=>ePos ⟨i,⟨sz (q i)-1,by have:0< sz (q i):=Qr l m S (q i); omega⟩⟩)
   (fun a b hab=>by
     show Qo (fun t=>sz (q t)) _< Qo (fun t=>sz (q t)) _
     rw [Qbj]
     exact Or.inl hab)
 have hemb_range:Set.range emb=(kpS:Set (Fin (l+1+m))):=by
  ext x
  simp only [Set.mem_range,Finset.mem_coe,kpS,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨Qk l m S (q i),Qg7 l m S (q i),?_⟩
    apply p.injective
    rw [Equiv.apply_symm_apply]
    symm
    change p (ePos ⟨i,⟨sz (q i)-1,_⟩⟩)=Qk l m S (q i)
    rw [hp_apply]
    exact Fin.ext (Qdy l m S (q i))
  · rintro ⟨v,hv,rfl⟩
    have hvr:v∈Set.range (Qk l m S):=by rw [Qc4]; exact hv
    obtain ⟨j,rfl⟩:=hvr
    refine ⟨q.symm j,?_⟩
    apply p.injective
    rw [Equiv.apply_symm_apply]
    change p (ePos ⟨q.symm j,⟨sz (q (q.symm j))-1,_⟩⟩)=Qk l m S j
    rw [hp_apply]
    have hqj:q (q.symm j)=j:=q.apply_symm_apply j
    apply Fin.ext
    change (Qo (Qx l m S)
     ⟨q (q.symm j),⟨Qx l m S (q (q.symm j))-1,_⟩⟩).val=(Qk l m S j).val
    rw [Qdy l m S (q (q.symm j)),hqj]
 have hemb_eq : ∀ i:Fin (k+1+m),epS i=emb i:=by
  intro i
  have hr1:Set.range epS=(kpS:Set (Fin (l+1+m))):=Finset.range_orderEmbOfFin kpS hkpS
  have hcard : ∀ (f:Fin (k+1+m) ↪o Fin (l+1+m)),
   Set.range f=(kpS:Set (Fin (l+1+m))) →
   ∀ t:Fin (k+1+m),f t=epS t:=by
   intro f hf t
   have hft:f t∈Set.range epS:=by rw [hr1,← hf]; exact ⟨t,rfl⟩
   obtain ⟨s,hs⟩:=hft
   have hst : s=t:=by
    apply Fin.ext
    have h1 : (kpS.filter (fun y=>y< f t)).card=t.val:=by
     have hbij2:(kpS.filter (fun y=>y< f t)).card =
      ((Finset.univ:Finset (Fin (k+1+m))).filter (fun u=>u< t)).card:=by
      refine Finset.card_bij (fun y hy=>?_) ?_ ?_ ?_
      · have hm:y∈Set.range f:=by rw [hf]; exact (Finset.mem_filter.mp hy).1
        exact Classical.choose hm
      · intro y hy
        have hm:y∈Set.range f:=by rw [hf]; exact (Finset.mem_filter.mp hy).1
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
        rw [←f.lt_iff_lt,Classical.choose_spec hm]
        exact hy.2
      · intro y₁ hy₁ y₂ hy₂ heq
        have hm₁:y₁∈Set.range f:=by rw [hf]; exact (Finset.mem_filter.mp hy₁).1
        have hm₂:y₂∈Set.range f:=by rw [hf]; exact (Finset.mem_filter.mp hy₂).1
        rw [←Classical.choose_spec hm₁,← Classical.choose_spec hm₂,heq]
      · intro u hu
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
        have hfu:f u∈kpS:=by
         have:f u∈Set.range f:=⟨u,rfl⟩
         rw [hf] at this; exact this
        refine ⟨f u,Finset.mem_filter.mpr ⟨hfu,f.strictMono hu⟩,?_⟩
        have hm:f u∈Set.range f:=⟨u,rfl⟩
        exact f.injective (Classical.choose_spec hm)
     rw [hbij2]
     have himg:((Finset.univ:Finset (Fin (k+1+m))).filter (fun u=>u< t)).image Fin.val =
      Finset.range t.val:=by
      ext y
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,
       Finset.mem_range]
      constructor
      · rintro ⟨u,hu,rfl⟩; exact hu
      · intro hy; exact ⟨⟨y,by omega⟩,hy,rfl⟩
     rw [←Finset.card_image_of_injective _ Fin.val_injective,himg,Finset.card_range]
    have h2:(kpS.filter (fun y=>y< epS s)).card=s.val:=by
     have hbij2:(kpS.filter (fun y=>y< epS s)).card =
      ((Finset.univ:Finset (Fin (k+1+m))).filter (fun u=>u< s)).card:=by
      refine Finset.card_bij (fun y hy=>?_) ?_ ?_ ?_
      · have hm:y∈Set.range epS:=by rw [hr1]; exact (Finset.mem_filter.mp hy).1
        exact Classical.choose hm
      · intro y hy
        have hm:y∈Set.range epS:=by rw [hr1]; exact (Finset.mem_filter.mp hy).1
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
        rw [←epS.lt_iff_lt,Classical.choose_spec hm]
        exact hy.2
      · intro y₁ hy₁ y₂ hy₂ heq
        have hm₁:y₁∈Set.range epS:=by rw [hr1]; exact (Finset.mem_filter.mp hy₁).1
        have hm₂:y₂∈Set.range epS:=by rw [hr1]; exact (Finset.mem_filter.mp hy₂).1
        rw [←Classical.choose_spec hm₁,← Classical.choose_spec hm₂,heq]
      · intro u hu
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hu
        refine ⟨epS u,Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem kpS hkpS u,epS.strictMono hu⟩,?_⟩
        have hm:epS u∈Set.range epS:=⟨u,rfl⟩
        exact epS.injective (Classical.choose_spec hm)
     rw [hbij2]
     have himg:((Finset.univ:Finset (Fin (k+1+m))).filter (fun u=>u< s)).image Fin.val =
      Finset.range s.val:=by
      ext y
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Fin.lt_def,
       Finset.mem_range]
      constructor
      · rintro ⟨u,hu,rfl⟩; exact hu
      · intro hy; exact ⟨⟨y,by omega⟩,hy,rfl⟩
     rw [←Finset.card_image_of_injective _ Fin.val_injective,himg,Finset.card_range]
    rw [hs] at h2
    omega
   rw [←hs,hst]
  exact (hcard emb hemb_range i).symm
 apply Equiv.ext
 intro i
 have hspec:=Qe7 p ((finCongr (by rw [hS])).symm i)
 have hspecS:Qk l m S
  ((finCongr (by rw [hS]:(Qb8 p).card+1+m=k+1+m))
    (Qco p ((finCongr (by rw [hS])).symm i)))=p (epS i):=by
  rw [Qp2 hS,hspec]
  congr 1
  exact Qi4 (by rw [hS]) _ hkpS (by rw [hS]) i
 have heq_val:Qk l m S
  ((finCongr (by rw [hS]:(Qb8 p).card+1+m=k+1+m))
    (Qco p ((finCongr (by rw [hS])).symm i)))=Qk l m S (q i):=by
  rw [hspecS,hemb_eq i]
  change p (ePos ⟨i,⟨sz (q i)-1,_⟩⟩)=Qk l m S (q i)
  rw [hp_apply]
  exact Fin.ext (Qdy l m S (q i))
 exact (Qk l m S).injective heq_val
private lemma Qkz {l m w:ℕ} (hm:1≤ m) {p:Equiv.Perm (Fin (l+1+m))}
 (hp:Qfr l m w p) :
 Qbu (Qb8 p) (Qco p)=p:=by
 let S:=Qb8 p
 let k:=S.card
 let q:Equiv.Perm (Fin (k+1+m)):=Qco p
 let sz:=Qx l m S
 let kp:Finset (Fin (l+1+m)):=(Qy l m S).map p.symm.toEmbedding
 have hkp:kp.card=k+1+m:=by rw [Finset.card_map,Qcy]
 let ep:Fin (k+1+m) ↪o Fin (l+1+m):=kp.orderEmbOfFin hkp
 have hspec:∀ i,Qk l m S (q i)=p (ep i):=Qe7 p
 have hsum_eq:(∑ i:Fin (k+1+m),sz (q i)) =∑j:Fin (k+1+m),sz j :=
  Equiv.sum_comp q sz
 have hsum2:(∑ j:Fin (k+1+m),sz j)=l+1+m:=Qcr l m S
 let ePos:(Σ i:Fin (k+1+m),Fin (sz (q i))) ≃ Fin (l+1+m) :=
  (Qo (fun i=>sz (q i))).trans (finCongr (hsum_eq.trans hsum2))
 let eValB:(Σ j:Fin (k+1+m),Fin (sz j)) ≃ Fin (l+1+m) :=
  (Qo sz).trans (finCongr hsum2)
 have hinf_apply:∀ (i:Fin (k+1+m)) (r:Fin (sz (q i))),
  Qbu S q (ePos ⟨i,r⟩)=eValB ⟨q i,r⟩:=fun i r=>Qdr S q i r
 have hstep_run:∀ (v:Fin (l+1+m)) (hvl:v.val< l),
  (⟨v.val,hvl⟩:Fin l)∉S →
  (p.symm ⟨v.val+1,by omega⟩).val=(p.symm v).val+1:=by
  intro v hvl hnotS
  have hlast_ne:p.symm v≠⟨l+m,by omega⟩:=by
   intro heq
   have h1:=congrArg p heq
   rw [Equiv.apply_symm_apply] at h1
   have h2:=hp.2.2.1 ⟨l+m,by omega⟩ rfl
   rw [←h1] at h2
   omega
  have hnext_lt:(p.symm v).val+1< l+1+m:=by
   have:=(p.symm v).isLt
   have:(p.symm v).val≠l+m:=fun h=>hlast_ne (Fin.ext h)
   omega
  have hnext_le:(p ⟨(p.symm v).val+1,hnext_lt⟩).val≤ l:=by
   by_contra hgt
   push Not at hgt
   apply hnotS
   simp only [S,Qb8,Finset.mem_filter,Finset.mem_univ,true_and]
   exact ⟨hnext_lt,hgt⟩
  have hlt_v:v< p ⟨(p.symm v).val+1,hnext_lt⟩:=by
   have h:=Qge hp (show p.symm v< ⟨(p.symm v).val+1,hnext_lt⟩ by
    show (p.symm v).val< (p.symm v).val+1; omega)
    (by rw [Equiv.apply_symm_apply]; omega) hnext_le
   rwa [Equiv.apply_symm_apply] at h
  have hge_v1:v.val+1≤ (p ⟨(p.symm v).val+1,hnext_lt⟩).val:=hlt_v
  have hle_v1:(p ⟨(p.symm v).val+1,hnext_lt⟩).val≤ v.val+1:=by
   by_contra hgt
   push Not at hgt
   have h1:=Qe2 hp (show v< ⟨v.val+1,by omega⟩ by
    show v.val< v.val+1; omega) (by dsimp; omega)
   have h2:=Qe2 hp
    (show (⟨v.val+1,by omega⟩:Fin (l+1+m))< p ⟨(p.symm v).val+1,hnext_lt⟩ from hgt)
    hnext_le
   rw [Equiv.symm_apply_apply] at h2
   have:(p.symm v).val< (p.symm ⟨v.val+1,by omega⟩).val:=h1
   have:(p.symm ⟨v.val+1,by omega⟩).val< (p.symm v).val+1:=h2
   omega
  have heq_p:p ⟨(p.symm v).val+1,hnext_lt⟩=⟨v.val+1,by omega⟩ :=
   Fin.ext (le_antisymm hle_v1 hge_v1)
  have heq_sym:p.symm ⟨v.val+1,by omega⟩=⟨(p.symm v).val+1,hnext_lt⟩:=by
   rw [←heq_p,Equiv.symm_apply_apply]
  exact congrArg Fin.val heq_sym
 have hpos_in_block:∀ (j:Fin (k+1+m)) (r:Fin (sz j)),
  (p.symm (eValB ⟨j,r⟩)).val+(sz j-1-r.val)=(ep (q.symm j)).val:=by
  intro j r
  have htop:(p.symm (eValB ⟨j,⟨sz j-1,by have:0< sz j:=Qr l m S j; omega⟩⟩)).val =
   (ep (q.symm j)).val:=by
   have hv_eq:eValB ⟨j,⟨sz j-1,by have:0< sz j:=Qr l m S j; omega⟩⟩=Qk l m S j :=
    Fin.ext (Qdy l m S j)
   rw [hv_eq]
   have h1:=hspec (q.symm j)
   rw [Equiv.apply_symm_apply] at h1
   rw [h1,Equiv.symm_apply_apply]
  generalize hd:sz j-1-r.val=d
  induction d generalizing r with
  | zero =>
    have hr_eq:r=⟨sz j-1,by have:0< sz j:=Qr l m S j; omega⟩:=by
     apply Fin.ext; change r.val=sz j-1; have:=r.isLt; omega
    rw [hr_eq,htop,add_zero]
  | succ d ih =>
    have hr1_lt:r.val+1< sz j:=by have:=r.isLt; omega
    let r1:Fin (sz j):=⟨r.val+1,hr1_lt⟩
    have hih:=ih r1 (by change sz j-1-(r.val+1)=d; omega)
    have hv_lt_eVal:(eValB ⟨j,r⟩).val< (Qk l m S j).val:=by
     have h1:(eValB ⟨j,r⟩).val=Ql sz j+r.val:=rfl
     have h2:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
     omega
    have hj_le_k:j.val≤ k:=by
     by_contra hgt
     push Not at hgt
     have:sz j=1:=Qda l m S j hgt
     omega
    have hv_lt_l:(eValB ⟨j,r⟩).val< l:=by
     have hle_l:(Qk l m S j).val≤ l:=by
      rcases lt_or_eq_of_le hj_le_k with hlt | heq
      · exact le_of_lt ((Qb9 l m S j).mpr hlt)
      · exact le_of_eq ((Qdx l m S j).mpr heq)
     omega
    have hnotS:(⟨(eValB ⟨j,r⟩).val,hv_lt_l⟩:Fin l)∉S:=by
     intro hmemS
     have hkv:eValB ⟨j,r⟩∈Qy l m S:=by
      simp only [Qy,Finset.mem_filter,Finset.mem_univ,true_and]
      exact Or.inl ⟨hv_lt_l,hmemS⟩
     have hr_ev:eValB ⟨j,r⟩∈Set.range (Qk l m S):=by rw [Qc4]; exact hkv
     obtain ⟨j',hj'⟩:=hr_ev
     have hj'_lt:j'< j:=by
      rw [←(Qk l m S).lt_iff_lt,hj']
      exact hv_lt_eVal
     have hj'_le_pred:(Qk l m S j').val< Ql sz j:=by
      have hj_lt:=j.isLt
      have h1:j'.val+1≤ j.val:=hj'_lt
      have hjne:j.val≠0:=by omega
      have h2:j'≤ ⟨j.val-1,by omega⟩:=by show j'.val≤ j.val-1; omega
      have h3:(Qk l m S j').val≤ (Qk l m S ⟨j.val-1,by omega⟩).val :=
       (Qk l m S).monotone h2
      have h4:Ql sz j+sz j=(Qk l m S j).val+1:=Q4 l m S j
      have h5:sz j=(Qk l m S j).val-(Qk l m S ⟨j.val-1,by omega⟩).val:=by
       unfold sz Qx; rw [dif_neg hjne]
      omega
     have hval_r:(eValB ⟨j,r⟩).val=Ql sz j+r.val:=rfl
     rw [hj'] at hj'_le_pred
     omega
    have hstep:=hstep_run (eValB ⟨j,r⟩) hv_lt_l hnotS
    have hr1_val:eValB ⟨j,r1⟩=⟨(eValB ⟨j,r⟩).val+1,by omega⟩:=by
     apply Fin.ext
     change Ql sz j+(r.val+1)=(Ql sz j+r.val)+1
     omega
    have hstep':(p.symm (eValB ⟨j,r1⟩)).val=(p.symm (eValB ⟨j,r⟩)).val+1:=by
     rw [hr1_val]; exact hstep
    omega
 have hep_exact:∀ i:Fin (k+1+m),
  (ep i).val+1=Ql (fun t=>sz (q t)) i+sz (q i):=by
  have hlow_pos:∀ i:Fin (k+1+m),
   (ep i).val+1≥ sz (q i) ∧
   ∀ (i':Fin (k+1+m)),i'< i→ (ep i').val+sz (q i)≤ (ep i).val:=by
   intro i
   have hsz_pos:0< sz (q i):=Qr l m S (q i)
   have h0:=hpos_in_block (q i) ⟨0,hsz_pos⟩
   rw [Equiv.symm_apply_apply] at h0
   have h0_nat:(⟨0,hsz_pos⟩:Fin (sz (q i))).val=0:=rfl
   rw [h0_nat] at h0
   refine ⟨by omega,fun i' hi'=>?_⟩
   have hpos0:(p.symm (eValB ⟨q i,⟨0,hsz_pos⟩⟩)).val =
    (ep i).val-(sz (q i)-1):=by omega
   by_contra hgt
   push Not at hgt
   have hi'_lt:(ep i').val< (ep i).val:=ep.strictMono hi'
   let r_hit:Fin (sz (q i)) :=
    ⟨(ep i').val-((ep i).val-(sz (q i)-1)),by omega⟩
   have hr_hit_val:r_hit.val=(ep i').val-((ep i).val-(sz (q i)-1)):=rfl
   have hr_hit_lt:r_hit.val< sz (q i)-1:=by rw [hr_hit_val]; omega
   have hpos_hit:=hpos_in_block (q i) r_hit
   rw [Equiv.symm_apply_apply] at hpos_hit
   have heq_pos:p.symm (eValB ⟨q i,r_hit⟩)=ep i':=by
    apply Fin.ext; rw [hr_hit_val] at hpos_hit; omega
   have hp_hit:p (ep i')=eValB ⟨q i,r_hit⟩:=by
    rw [←heq_pos,Equiv.apply_symm_apply]
   rw [←hspec i'] at hp_hit
   have hv_lt:(eValB ⟨q i,r_hit⟩).val< (Qk l m S (q i)).val:=by
    have h1:(eValB ⟨q i,r_hit⟩).val=Ql sz (q i)+r_hit.val:=rfl
    have h2:Ql sz (q i)+sz (q i)=(Qk l m S (q i)).val+1 :=
     Q4 l m S (q i)
    omega
   have hqi'_lt:q i'< q i:=by
    rw [←(Qk l m S).lt_iff_lt,hp_hit]
    exact hv_lt
   have hle_pred:(Qk l m S (q i')).val< Ql sz (q i):=by
    have hqi_lt:=(q i).isLt
    have hne:(q i).val≠0:=by have:(q i').val< (q i).val:=hqi'_lt; omega
    have h2:q i'≤ ⟨(q i).val-1,by omega⟩:=by
     show (q i').val≤ (q i).val-1; have:(q i').val< (q i).val:=hqi'_lt; omega
    have h3:(Qk l m S (q i')).val≤ (Qk l m S ⟨(q i).val-1,by omega⟩).val :=
     (Qk l m S).monotone h2
    have h4:Ql sz (q i)+sz (q i)=(Qk l m S (q i)).val+1 :=
     Q4 l m S (q i)
    have h5:sz (q i)=(Qk l m S (q i)).val-(Qk l m S ⟨(q i).val-1,by omega⟩).val:=by
     unfold sz Qx; rw [dif_neg hne]
    omega
   have hval_hit:(eValB ⟨q i,r_hit⟩).val=Ql sz (q i)+r_hit.val:=rfl
   rw [hp_hit] at hle_pred
   omega
  have hlb:∀ i:Fin (k+1+m),
   Ql (fun t=>sz (q t)) i+sz (q i)≤ (ep i).val+1:=by
   rintro ⟨iv,hiv⟩
   induction iv with
   | zero =>
     rw [Qgw (by omega),zero_add]
     exact (hlow_pos ⟨0,hiv⟩).1
   | succ t ih =>
     have hsucc:=Qfd (fun u=>sz (q u)) ⟨t,by omega⟩ hiv
     dsimp only at hsucc
     rw [hsucc]
     have h1:=ih (by omega)
     have h2:=(hlow_pos ⟨t+1,hiv⟩).2 ⟨t,by omega⟩ (by show t< t+1; omega)
     omega
  have hlast_eq:(ep ⟨k+m,by omega⟩).val+1=l+1+m:=by
   have hmem_last:(⟨l+m,by omega⟩:Fin (l+1+m))∈kp:=by
    simp only [kp,Finset.mem_map,Equiv.toEmbedding_apply]
    refine ⟨⟨l,by omega⟩,by simp [Qy],?_⟩
    apply p.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (hp.2.2.1 ⟨l+m,by omega⟩ rfl).symm
   have hr:(⟨l+m,by omega⟩:Fin (l+1+m))∈Set.range ep:=by
    rw [Finset.range_orderEmbOfFin kp hkp]; exact hmem_last
   obtain ⟨j,hj⟩:=hr
   have hle:(⟨l+m,by omega⟩:Fin (l+1+m))≤ ep ⟨k+m,by omega⟩ :=
    hj ▸ ep.monotone (by show j.val≤ k+m; have:=j.isLt; omega)
   have hle_val:l+m≤ (ep ⟨k+m,by omega⟩).val:=hle
   have hlt:(ep ⟨k+m,by omega⟩).val< l+1+m:=(ep ⟨k+m,by omega⟩).isLt
   omega
  have hub:∀ i:Fin (k+1+m),
   (ep i).val+1≤ Ql (fun t=>sz (q t)) i+sz (q i):=by
   intro i
   generalize hd:k+m-i.val=d
   induction d generalizing i with
   | zero =>
     have hieq:i=⟨k+m,by omega⟩:=Fin.ext (by change i.val=k+m; have:=i.isLt; omega)
     rw [hieq,hlast_eq]
     have hall:insert (⟨k+m,by omega⟩:Fin (k+1+m))
      (Finset.univ.filter (fun t:Fin (k+1+m)=>t< ⟨k+m,by omega⟩))=Finset.univ:=by
      ext t
      simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,
       Fin.ext_iff,Fin.lt_def,iff_true]
      change t.val=k+m∨t.val< k+m
      have:=t.isLt
      omega
     have hnot:(⟨k+m,by omega⟩:Fin (k+1+m)) ∉
      Finset.univ.filter (fun t:Fin (k+1+m)=>t< ⟨k+m,by omega⟩):=by simp
     have hsum:∑ t:Fin (k+1+m),sz (q t) =
      Ql (fun t=>sz (q t)) ⟨k+m,by omega⟩+sz (q ⟨k+m,by omega⟩):=by
      rw [←hall,Finset.sum_insert hnot,add_comm]; rfl
     rw [←hsum,hsum_eq,hsum2]
   | succ d ih =>
     have hi1:i.val+1< k+1+m:=by omega
     let i_next:Fin (k+1+m):=⟨i.val+1,hi1⟩
     have hnext_ub:=ih i_next (by dsimp [i_next]; omega)
     have hsucc:=Qfd (fun t=>sz (q t)) i hi1
     dsimp only [i_next] at hnext_ub
     rw [hsucc] at hnext_ub
     have hgap:=(hlow_pos i_next).2 i (by show i.val< i.val+1; omega)
     dsimp only [i_next] at hgap
     omega
  intro i
  exact le_antisymm (hub i) (hlb i)
 apply Equiv.ext
 intro x
 obtain ⟨⟨i,r⟩,rfl⟩:=ePos.surjective x
 rw [hinf_apply]
 have hpos:=hpos_in_block (q i) r
 rw [Equiv.symm_apply_apply] at hpos
 have hep:=hep_exact i
 have heq:p.symm (eValB ⟨q i,r⟩)=ePos ⟨i,r⟩:=by
  apply Fin.ext
  change (p.symm (eValB ⟨q i,r⟩)).val=Ql (fun t=>sz (q t)) i+r.val
  have hsz:0< sz (q i):=Qr l m S (q i)
  have hr:=r.isLt
  omega
 have hp_eq:=congrArg p heq
 rw [Equiv.apply_symm_apply] at hp_eq
 exact hp_eq
private theorem Qiq (l m w:ℕ) (hm:1≤ m) :
 Nat.card {p:Equiv.Perm (Fin (l+1+m)) // Qfr l m w p} =
  ∑ k∈Finset.range (l+1),l.choose k *
    Nat.card {q:Equiv.Perm (Fin (k+1+m)) // Qe5 k m w q}:=by
 classical
 let e : {p:Equiv.Perm (Fin (l+1+m)) // Qfr l m w p} ≃
     Σ S:Finset (Fin l),{q:Equiv.Perm (Fin (S.card+1+m)) // Qe5 S.card m w q} :=
  { toFun:=fun ⟨p,hp⟩=>⟨Qb8 p,⟨Qco p,Qjp hm hp⟩⟩
    invFun:=fun ⟨S,⟨q,hq⟩⟩=>⟨Qbu S q,Qjo hm S hq⟩
    left_inv:=fun ⟨p,hp⟩=>Subtype.ext (Qkz hm hp)
    right_inv:=fun ⟨S,⟨q,hq⟩⟩=>by
     have hS:Qb8 (Qbu S q)=S:=Qkw hm S hq
     exact Sigma.ext hS (Qjm hS (Qk6 hm S hq hS)) }
 rw [Nat.card_eq_fintype_card,Fintype.card_congr e,Fintype.card_sigma]
 rw [← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.range (l+1))
  (g:=fun S:Finset (Fin l)=>S.card)
  (fun S _=>Finset.mem_range.mpr (by
    have:=Finset.card_le_univ S
    simp only [Finset.card_univ,Fintype.card_fin] at this
    omega))]
 apply Finset.sum_congr rfl
 intro k _
 have hconst:∑ S∈Finset.univ.filter (fun S:Finset (Fin l)=>S.card=k),
  Fintype.card {q:Equiv.Perm (Fin (S.card+1+m)) // Qe5 S.card m w q} =
  ∑ _S∈Finset.univ.filter (fun S:Finset (Fin l)=>S.card=k),
  Nat.card {q:Equiv.Perm (Fin (k+1+m)) // Qe5 k m w q}:=by
  apply Finset.sum_congr rfl
  intro S hS
  have hSk:S.card=k:=(Finset.mem_filter.mp hS).2
  rw [←Nat.card_eq_fintype_card]
  subst hSk
  rfl
 rw [hconst,Finset.sum_const,smul_eq_mul]
 congr 1
 have hpow:Finset.univ.filter (fun S:Finset (Fin l)=>S.card=k) =
  (Finset.univ:Finset (Fin l)).powersetCard k:=by
  ext S
  simp [Finset.mem_powersetCard]
 rw [hpow,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
end OMA_a022558_R1_H2_R1_H3_R1_H1_Aux
theorem Qiu:OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H1:=by
 intro u E hu hE l m w hm
 rw [hu l m w]
 have hEq:(∑ k∈Finset.range (l+1),((l.choose k:ℕ):ℤ)*E k m w) =
  ((∑ k∈Finset.range (l+1),l.choose k *
    Nat.card {q:Equiv.Perm (Fin (k+1+m)) //
     OMA_a022558_R1_H2_R1_H3_R1_H1_Aux.Qe5 k m w q}:ℕ):ℤ):=by
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  rw [hE k m w]
  rfl
 rw [hEq]
 change ((Nat.card {p:Equiv.Perm (Fin (l+1+m)) //
  OMA_a022558_R1_H2_R1_H3_R1_H1_Aux.Qfr l m w p}:ℕ):ℤ)=_
 exact congrArg Nat.cast (OMA_a022558_R1_H2_R1_H3_R1_H1_Aux.Qiq l m w hm)
end
section
namespace SkewGluing
open OMA.S_oeis_a022558 (AvoidsPattern)
variable {n:ℕ} {p:Fin n→ ℕ} {S D:Fin n→ Prop}
structure Clean (p:Fin n→ ℕ) (S:Fin n→ Prop):Prop where
 four:∀ a b c d,a< b→ b< c→ c< d →
  p b< p a→ p a< p d→ p d< p c→ S a→ S b→ S c→ S d→ False
 six:∀ a b c d e f,a< b→ b< c→ c< d→ d< e→ e< f →
  p b< p d→ p d< p f→ p f< p a→ p a< p c→ p c< p e →
  S a→ S b→ S c→ S d→ S e→ S f→ False
lemma Clean.restrict (h:Clean p S) (sub:∀ i,D i→ S i):Clean p D where
 four a b c d ab bc cd ba ad dc A B C D' :=
  h.four a b c d ab bc cd ba ad dc (sub _ A) (sub _ B) (sub _ C) (sub _ D')
 six a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F :=
  h.six a b c d e f ab bc cd de ef bd df fa ac ce
   (sub _ A) (sub _ B) (sub _ C) (sub _ D') (sub _ E) (sub _ F)
abbrev Qjk (p:Fin n→ ℕ):=Clean p (fun _=>True)
abbrev values (q:Equiv.Perm (Fin n)) (i:Fin n):ℕ:=(q i).val
set_option maxHeartbeats 1600000 in
theorem Qde (q:Equiv.Perm (Fin n)) :
 (AvoidsPattern q ![2,1,4,3]∧AvoidsPattern q ![4,1,5,2,6,3])↔Qjk (values q):=by
 constructor
 · rintro ⟨h4,h6⟩
   constructor
   · intro a b c d ab bc cd ba ad dc _ _ _ _
     let g:Fin 4→ Fin n:=![a,b,c,d]
     have hm:StrictMono g:=by
      intro i j hij
      fin_cases i<;> fin_cases j<;> simp [g,Fin.lt_def,-Fin.val_fin_lt] at hij ⊢<;> omega
     apply h4
     refine ⟨OrderEmbedding.ofStrictMono g hm,fun i j=>?_⟩
     unfold values at ba ad dc
     fin_cases i<;> fin_cases j <;>
      simp [g,Fin.lt_def,OrderEmbedding.ofStrictMono,-Fin.val_fin_lt]<;> omega
   · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
     let g:Fin 6→ Fin n:=![a,b,c,d,e,f]
     have hm:StrictMono g:=by
      intro i j hij
      fin_cases i<;> fin_cases j<;> simp [g,Fin.lt_def,-Fin.val_fin_lt] at hij ⊢<;> omega
     apply h6
     refine ⟨OrderEmbedding.ofStrictMono g hm,fun i j=>?_⟩
     unfold values at bd df fa ac ce
     fin_cases i<;> fin_cases j <;>
      simp [g,Fin.lt_def,OrderEmbedding.ofStrictMono,-Fin.val_fin_lt]<;> omega
 · intro h
   constructor
   · rintro ⟨g,H⟩
     exact h.four (g 0) (g 1) (g 2) (g 3)
      (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide))
      ((H 1 0).mpr (by decide)) ((H 0 3).mpr (by decide)) ((H 3 2).mpr (by decide))
      trivial trivial trivial trivial
   · rintro ⟨g,H⟩
     exact h.six (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
      (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide))
      (g.strictMono (by decide)) (g.strictMono (by decide))
      ((H 1 3).mpr (by decide)) ((H 3 5).mpr (by decide)) ((H 5 0).mpr (by decide))
      ((H 0 2).mpr (by decide)) ((H 2 4).mpr (by decide))
      trivial trivial trivial trivial trivial trivial
def Qfp (p:Fin n→ ℕ) (S:Fin n→ Prop) (t:ℕ):Prop :=
 ∀ i j,S i→ S j→ i< j→ t< p i→ t< p j→ p i< p j
def Qc7 (p:Fin n→ ℕ) (S:Fin n→ Prop) (t:ℕ):Prop :=
 ∀ i j k l,S i→ S j→ S k→ S l→ i< j→ j< k→ k< l →
   t< p i→ p j≤ t→ t< p k→ p l≤ t→ p l< p j
def Ql5 (p:Fin n→ ℕ) (S:Fin n→ Prop) (t:ℕ) (i:Fin n):Prop :=
 S i∧(p i≤ t∨∀ j,S j→ j< i→ p j≤ t)
variable {t:ℕ}
private lemma Qjt (inc:Qfp p S t) (sep:Qc7 p S t)
 {b c d:Fin n} (B:S b) (C:S c) (D':S d)
 (bc:b< c) (cd:c< d) (bd:p b< p d) (dc:p d< p c) (hc:t< p c) :
 p d≤ t∧(∀ i,S i→ i≤ b→ p i≤ t) ∧
   ∃ k,b< k∧k< d∧t< p k∧Ql5 p S t k:=by
 classical
 have nd:p d≤ t:=by
  by_contra h
  exact (not_lt.mpr dc.le) (inc c d C D' cd hc (by omega))
 have small:∀ i,S i→ i≤ b→ p i≤ t:=by
  intro i I ib
  by_contra hi
  have ib':i< b:=lt_of_le_of_ne ib (by intro e; subst i; omega)
  have:=sep i b c d I B C D' ib' bc cd (by omega) (by omega) hc nd
  omega
 let U:=Finset.univ.filter (fun i=>S i∧t< p i)
 have mc:c∈U:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,C,hc⟩
 let k:=U.min' ⟨c,mc⟩
 obtain ⟨_,K,hk⟩:=Finset.mem_filter.mp (show k∈U from Finset.min'_mem U _)
 have kc:k≤ c:=Finset.min'_le U c mc
 have bk:b< k:=lt_of_not_ge fun h=>(not_lt.mpr (small k K h)) hk
 refine ⟨nd,small,k,bk,lt_of_le_of_lt kc cd,hk,K,Or.inr ?_⟩
 intro j J jk
 by_contra hj
 have mj:j∈U:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,J,by omega⟩
 exact not_lt.mpr (show k≤ j from Finset.min'_le U j mj) jk
theorem collapse (inc:Qfp p S t) (sep:Qc7 p S t) :
 Clean p S↔Clean p (Ql5 p S t):=by
 refine ⟨fun h=>h.restrict fun _ hi=>hi.1,?_⟩
 intro h
 constructor
 · intro a b c d ab bc cd ba ad dc A B C D'
   by_cases hc:t< p c
   · obtain ⟨nd,sm,k,bk,kd,hk,K⟩:=Qjt inc sep B C D' bc cd (by omega) dc hc
     exact h.four a b k d ab bk kd ba ad (by omega)
      ⟨A,Or.inl (by omega)⟩ ⟨B,Or.inl (by omega)⟩ K ⟨D',Or.inl nd⟩
   · exact h.four a b c d ab bc cd ba ad dc
      ⟨A,Or.inl (by omega)⟩ ⟨B,Or.inl (by omega)⟩
      ⟨C,Or.inl (by omega)⟩ ⟨D',Or.inl (by omega)⟩
 · intro a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F
   by_cases he:t< p e
   · obtain ⟨nf,sm,k,dk,kf,hk,K⟩:=Qjt inc sep D' E F de ef df (by omega) he
     have nc:=sm c C cd.le
     exact h.six a b c d k f ab bc cd dk kf bd df fa ac (by omega)
      ⟨A,Or.inl (by omega)⟩ ⟨B,Or.inl (by omega)⟩ ⟨C,Or.inl nc⟩
      ⟨D',Or.inl (by omega)⟩ K ⟨F,Or.inl nf⟩
   · exact h.six a b c d e f ab bc cd de ef bd df fa ac ce
      ⟨A,Or.inl (by omega)⟩ ⟨B,Or.inl (by omega)⟩ ⟨C,Or.inl (by omega)⟩
      ⟨D',Or.inl (by omega)⟩ ⟨E,Or.inl (by omega)⟩ ⟨F,Or.inl (by omega)⟩
structure Frame (p:Fin n→ ℕ) (h s z:Fin n):Prop where
 inj:Function.Injective p
 last:∀ i,i≤ z
 hs:h< s
 sz:s< z
 low:p s< p z
 high:p z< p h
 first:∀ i,i≤ s→ p z< p i→ p h≤ p i
 ordered:∀ i j,i< j→ p i≤ p z→ p j≤ p z→ p i< p j
variable {h s z:Fin n}
def Tail (s:Fin n) (i:Fin n):=s< i
def Skeleton (p:Fin n→ ℕ) (h s z:Fin n) (i:Fin n) :=
 i≤ s∨p h< p i∨i=z
lemma Frame.after (u:Frame p h s z) {i:Fin n} (si:s< i):p s< p i:=by
 by_cases hi:p i≤ p z
 · exact u.ordered s i si u.low.le hi
 · exact lt_trans u.low (lt_of_not_ge hi)
lemma Frame.desc (u:Frame p h s z) {a b:Fin n} (as':a≤ s)
 (ab:a< b) (ba:p b< p a):a< s∧p h≤ p a:=by
 have az:p z< p a:=by
  by_contra ha
  have:=u.ordered a b ab (by omega) (by omega)
  omega
 have:=u.low
 exact ⟨lt_of_le_of_ne as' (by intro e; subst a; omega),u.first _ as' az⟩
lemma Frame.Qix (u:Frame p h s z) (clean:Clean p (Skeleton p h s z)) :
 Qfp p (Tail s) (p h):=by
 intro i j si _ ij hi hj
 have ne:p i≠p j:=u.inj.ne ij.ne
 have sh:=lt_trans u.low u.high
 by_contra bad
 exact clean.four h s i j u.hs si ij sh hj (by omega)
  (.inl u.hs.le) (.inl le_rfl) (.inr (.inl hi)) (.inr (.inl hj))
lemma Frame.Qpi (u:Frame p h s z) (clean:Qjk p) :
 Qc7 p (Tail s) (p h):=by
 intro i j k l si sj sk sl ij jk kl hi nj hk nl
 have ne:p j≠p l:=u.inj.ne (lt_trans jk kl).ne
 have ne':p h≠p l:=u.inj.ne (lt_trans u.hs sl).ne
 have ik:=u.Qix (clean.restrict (D:=Skeleton p h s z) (fun _ _=>trivial))
  i k si sk (lt_trans ij jk) hi hk
 by_contra bad
 exact clean.six h s i j k l u.hs si ij jk kl (u.after sj)
  (by omega) (by omega) hi ik trivial trivial trivial trivial trivial trivial
private lemma Qh6 (inc:Qfp p (Tail s) t) {i j:Fin n}
 (si:s< i) (ij:i< j) (ji:p j< p i):p j≤ t:=by
 by_contra hj
 exact (not_lt.mpr ji.le) (inc i j si (lt_trans si ij) ij (by omega) (by omega))
private theorem join (u:Frame p h s z) (sk:Clean p (Skeleton p h s z))
 (ta:Clean p (Tail s)) (sep:Qc7 p (Tail s) (p h)):Qjk p:=by
 have inc:=u.Qix sk
 have pre:∀ i,i≤ s→ Skeleton p h s z i:=fun _ v=>.inl v
 have marked:∀ i,p h< p i→ Skeleton p h s z i:=fun _ v=>.inr (.inl v)
 have endZ:Skeleton p h s z z:=.inr (.inr rfl)
 constructor
 · intro a b c d ab bc cd ba ad dc _ _ _ _
   by_cases sa:s< a
   · exact ta.four a b c d ab bc cd ba ad dc sa (by unfold Tail; omega)
      (by unfold Tail; omega) (by unfold Tail; omega)
   obtain ⟨as',ha⟩:=u.desc (le_of_not_gt sa) ab ba
   have hd:=lt_of_le_of_lt ha ad
   have cs:c≤ s:=le_of_not_gt fun sc=>not_lt.mpr (Qh6 inc sc cd dc) hd
   exact sk.four a b c d ab bc cd ba ad dc (pre _ as'.le) (pre _ (by omega))
    (pre _ cs) (marked _ hd)
 · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
   by_cases sa:s< a
   · exact ta.six a b c d e f ab bc cd de ef bd df fa ac ce sa
      (by unfold Tail; omega) (by unfold Tail; omega) (by unfold Tail; omega)
      (by unfold Tail; omega) (by unfold Tail; omega)
   obtain ⟨as',ha⟩:=u.desc (le_of_not_gt sa) ab (by omega)
   have hc:=lt_of_le_of_lt ha ac
   have he:=lt_trans hc ce
   have A:=pre _ as'.le
   have C:=marked _ hc
   have E:=marked _ he
   by_cases sc:s< c
   · have se:=lt_trans sc (lt_trans cd de)
     have nd:=Qh6 inc sc cd (by omega)
     have nf:=Qh6 inc se ef (by omega)
     have:=sep c d e f sc (lt_trans sc cd) se (lt_trans se ef)
      cd de ef hc nd he nf
     omega
   have cs:c< s:=lt_of_le_of_ne (le_of_not_gt sc)
    (by intro eq; subst c; have:=u.low; have:=u.high; omega)
   have B:=pre b (by omega)
   by_cases hf:p h< p f
   · have es:e≤ s:=le_of_not_gt fun se =>
      not_lt.mpr (Qh6 inc se ef (by omega)) hf
     exact sk.six a b c d e f ab bc cd de ef bd df fa ac ce A B C
      (pre _ (by omega)) E (marked _ hf)
   have ez:=lt_of_lt_of_le ef (u.last f)
   have za:=lt_of_lt_of_le u.high ha
   by_cases sd:s< d
   · have bz:p b≤ p z:=by
      by_contra h'
      have:=u.first b (by omega) (by omega)
      omega
     have bs':=u.ordered b s (by omega) bz u.low.le
     exact sk.six a b c s e z ab bc cs (lt_trans sd de) ez
      bs' u.low za ac ce A B C (pre _ le_rfl) E endZ
   · have dz:p d≤ p z:=by
      by_contra h'
      have:=u.first d (le_of_not_gt sd) (by omega)
      omega
     have dz':=u.ordered d z (lt_trans de ez) dz le_rfl
     exact sk.six a b c d e z ab bc cd de ez bd dz' za ac ce A B C
      (pre _ (le_of_not_gt sd)) E endZ
theorem Qi1 (u:Frame p h s z) :
 Qjk p↔Clean p (Skeleton p h s z)∧Qc7 p (Tail s) (p h) ∧
  Clean p (Ql5 p (Tail s) (p h)):=by
 constructor
 · intro good
   exact ⟨good.restrict fun _ _=>trivial,u.Qpi good,good.restrict fun _ _=>trivial⟩
 · rintro ⟨sk,sep,sm⟩
   exact join u sk ((collapse (u.Qix sk) sep).mpr sm) sep
theorem Qrr (u:Frame p h s z) (sep:Qc7 p (Tail s) (p h))
 {i j k:Fin n} (si:s< i) (ij:i< j) (jk:j< k)
 (hi:p h< p i) (hk:p h< p k):p z< p j:=by
 have zh:=u.high
 have kz:k< z:=lt_of_le_of_ne (u.last k) (by intro h'; subst k; omega)
 by_contra small
 exact small (sep i j k z si (lt_trans si ij) (lt_trans si (lt_trans ij jk)) u.sz
  ij jk kz hi (by omega) hk zh.le)
theorem Qjb (endZ:∀ i,i≤ z)
 (one:∀ a b,S a→ S b→ a< b→ p a< p z→ p b< p z→ False) :
 Clean p S↔Clean p (fun i=>S i∧i< z):=by
 refine ⟨fun h'=>h'.restrict fun _ hi=>hi.1,?_⟩
 intro ok
 constructor
 · intro a b c d ab bc cd ba ad dc A B C D'
   rcases (endZ d).eq_or_lt with rfl | dz
   · exact one a b A B ab ad (lt_trans ba ad)
   exact ok.four a b c d ab bc cd ba ad dc ⟨A,by omega⟩ ⟨B,by omega⟩ ⟨C,by omega⟩ ⟨D',dz⟩
 · intro a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F
   rcases (endZ f).eq_or_lt with rfl | fz
   · exact one b d B D' (lt_trans bc cd) (lt_trans bd df) df
   exact ok.six a b c d e f ab bc cd de ef bd df fa ac ce
    ⟨A,by omega⟩ ⟨B,by omega⟩ ⟨C,by omega⟩ ⟨D',by omega⟩ ⟨E,by omega⟩ ⟨F,fz⟩
theorem Qrd (q:Equiv.Perm (Fin n)) (u:Frame (values q) h s z)
 (one:∀ a b,s< a→ a< b→ q a< q z→ q b< q z→ False) :
 (AvoidsPattern q ![2,1,4,3]∧AvoidsPattern q ![4,1,5,2,6,3]) ↔
 Clean (values q) (Skeleton (values q) h s z) ∧
 Qc7 (values q) (Tail s) (values q h) ∧
 Clean (values q) (fun i=>Ql5 (values q) (Tail s) (values q h) i∧i< z):=by
 rw [Qde,Qi1 u,Qjb (S:=Ql5 (values q) (Tail s) (values q h))
  u.last (fun a b A _ ab az bz=>one a b A.1 ab az bz)]
def Core (p:Fin n→ ℕ) (h s:Fin n) (i:Fin n):=i< s∨p h< p i
theorem Qqr (u:Frame p h s z) (first:∀ i,i< s→ p z< p i) :
 Qjk p↔Clean p (Core p h s)∧Qfp p (Tail s) (p h) ∧
  Qc7 p (Tail s) (p h)∧Clean p (Ql5 p (Tail s) (p h)):=by
 rw [Qi1 u]
 refine ⟨fun ⟨sk,sep,sm⟩ =>
  ⟨sk.restrict (fun _ hi=>hi.elim (fun v=>.inl v.le) (fun v=>.inr (.inl v))),
    u.Qix sk,sep,sm⟩,?_⟩
 rintro ⟨co,inc,sep,sm⟩
 refine ⟨?_,sep,sm⟩
 have zh:=u.high
 have ls:=u.low
 have sz:=u.sz
 have only:∀ i,Skeleton p h s z i→ p i< p z→ i=s:=by
  intro i hi iz
  rcases hi with hi|hi|rfl
  · exact hi.eq_or_lt.resolve_right (fun v=>not_lt.mpr iz.le (first _ v))
  · omega
  · omega
 have sn:∀ i,Skeleton p h s z i→ i< z→ ¬ i< s→ i=s∨p h< p i:=by
  intro i hi iz is'
  rcases hi with hi|hi|hi<;> omega
 apply (Qjb u.last (fun a b A B ab az bz =>
  ab.ne ((only a A az).trans (only b B bz).symm))).mpr
 have pair:∀ a b,(Skeleton p h s z a∧a< z)→ (Skeleton p h s z b∧b< z) →
  a< b→ p b< p a→ a< s:=by
  intro a b A B ab ba
  by_contra ha
  obtain ha|ha:=sn _ A.1 A.2 ha
  · subst a
    exact not_lt.mpr ba.le (u.after ab)
  obtain hb|hb:=sn _ B.1 B.2 (by omega)
  · have:=first a (by omega)
    omega
  have sa:s< a:=by
   rcases lt_trichotomy a s with v|v|v
   · exact False.elim ((not_lt.mpr (show s≤ a from by omega)) v)
   · subst a; omega
   · exact v
  exact not_lt.mpr ba.le (inc a b sa (lt_trans sa ab) ab ha hb)
 constructor
 · intro a b c d ab bc cd ba ad dc A B C D'
   have cs:=pair c d C D' cd dc
   have za:=first a (by omega)
   have ha:=u.first a (by omega) za
   exact co.four a b c d ab bc cd ba ad dc (.inl (by omega)) (.inl (by omega))
    (.inl cs) (.inr (by omega))
 · intro a b c d e f ab bc cd de ef bd df fa ac ce A B C D' E F
   have es:=pair e f E F ef (by omega)
   have zd:=first d (by omega)
   have hd:=u.first d (by omega) zd
   exact co.six a b c d e f ab bc cd de ef bd df fa ac ce
    (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
    (.inl (by omega)) (.inl es) (.inr (by omega))
structure Block (p:Fin n→ ℕ) (m w v:Fin n):Prop where
 inj:Function.Injective p
 mw:m< w
 wv:w≤ v
 bound:∀ i,w≤ i→ p i≤ p v
 Qb7:∀ i,m≤ i→ i< w→ p v< p i
def Qhb (p:Fin n→ ℕ) (w v:Fin n):Prop :=
 ∀ i j,i< j→ j< w→ p i≤ p v→ p j≤ p v→ p i< p j
variable {m w v:Fin n}
theorem Qmd (u:Block p m w v) :
 Qjk p↔Qhb p w v ∧
  Clean p (fun i=>i< w∨i=v)∧Clean p (fun i=>p i≤ p v):=by
 constructor
 · intro good
   refine ⟨?_,good.restrict fun _ _=>trivial,good.restrict fun _ _=>trivial⟩
   intro i j ij jw iv jv
   have jm:j< m:=lt_of_not_ge fun mj=>not_lt.mpr jv (u.Qb7 _ mj jw)
   have iv':=lt_of_le_of_ne iv (u.inj.ne (lt_of_lt_of_le (lt_trans ij jw) u.wv).ne)
   have ine:=u.inj.ne ij.ne
   by_contra ji
   exact good.four i j m v ij jm (lt_of_lt_of_le u.mw u.wv)
    (by omega) iv' (u.Qb7 m le_rfl u.mw) trivial trivial trivial trivial
 rintro ⟨ord,hi,lo⟩
 have Qdp:∀ i,p v< p i→ i< w :=
  fun i H=>lt_of_not_ge fun wi=>not_lt.mpr (u.bound i wi) H
 have after:∀ a b,a< b→ p b< p a→ p a≤ p v→ w≤ b:=by
  intro a b ab ba av
  exact le_of_not_gt fun bw=>not_lt.mpr ba.le (ord a b ab bw av (by omega))
 constructor
 · intro a b c d ab bc cd ba ad dc _ _ _ _
   by_cases av:p a≤ p v
   · have wb:=after a b ab ba av
     exact lo.four a b c d ab bc cd ba ad dc av (u.bound b wb)
      (u.bound c (by omega)) (u.bound d (by omega))
   · have dw:=Qdp d (by omega)
     exact hi.four a b c d ab bc cd ba ad dc
      (.inl (by omega)) (.inl (by omega)) (.inl (by omega)) (.inl dw)
 · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
   by_cases av:p a≤ p v
   · have wb:=after a b ab (by omega) av
     exact lo.six a b c d e f ab bc cd de ef bd df fa ac ce av
      (u.bound b wb) (u.bound c (by omega)) (u.bound d (by omega))
      (u.bound e (by omega)) (u.bound f (by omega))
   · by_cases fw:f< w
     · exact hi.six a b c d e f ab bc cd de ef bd df fa ac ce
        (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
        (.inl (by omega)) (.inl (by omega)) (.inl fw)
     have fv:=u.bound f (le_of_not_gt fw)
     have ew:=Qdp e (by omega)
     exact hi.six a b c d e v ab bc cd de (lt_of_lt_of_le ew u.wv)
      bd (by omega) (by omega) ac ce
      (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
      (.inl (by omega)) (.inl ew) (.inr rfl)
end SkewGluing
namespace SkewGluing
open OMA.S_oeis_a022558 (AvoidsPattern)
variable {n m k:ℕ} {p:Equiv.Perm (Fin n)} {q:Equiv.Perm (Fin m)}
 {r:Equiv.Perm (Fin k)} {D:Fin n→ Prop}
 {e:Fin m ↪o Fin n} {g:Fin k ↪o Fin m}
structure Selection (p:Equiv.Perm (Fin n)) (D:Fin n→ Prop)
 (q:Equiv.Perm (Fin m)) (e:Fin m ↪o Fin n):Prop where
 indices:∀ i,D i↔∃ j,e j=i
 rel:∀ i j,q i< q j↔p (e i)< p (e j)
lemma Selection.mem (sel:Selection p D q e) (i):D (e i) :=
 (sel.indices _).mpr ⟨i,rfl⟩
theorem Qrn (p:Equiv.Perm (Fin n)) (I:Finset (Fin n)) :
 ∃ (q:Equiv.Perm (Fin I.card)) (e:Fin I.card ↪o Fin n),
   Selection p (fun i=>i∈I) q e:=by
 let e:=I.orderEmbOfFin rfl
 let V:=I.image p
 have size:V.card=I.card:=Finset.card_image_of_injective _ p.injective
 let f:Fin I.card→ V:=fun i =>
  ⟨p (e i),Finset.mem_image.mpr ⟨e i,I.orderEmbOfFin_mem rfl i,rfl⟩⟩
 let rank:=(V.orderIsoOfFin size).symm
 have inj:Function.Injective (fun i=>rank (f i)):=by
  intro i j eq
  exact e.injective (p.injective (congrArg Subtype.val (rank.injective eq)))
 let q:=Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
 refine ⟨q,e,?_,?_⟩
 · intro i
   change i∈(I:Set (Fin n))↔i∈Set.range e
   rw [show Set.range e=(I:Set (Fin n)) from I.range_orderEmbOfFin rfl]
 · intro i j
   exact rank.lt_iff_lt (x:=f i) (y:=f j)
theorem Qmj {q':Equiv.Perm (Fin m)} (sel:Selection p D q e)
 (sel':Selection p D q' e):q=q':=by
 have mono:StrictMono (fun x=>q' (q.symm x)):=by
  intro i j ij
  apply (sel'.rel _ _).mpr
  apply (sel.rel _ _).mp
  simpa only [Equiv.apply_symm_apply] using ij
 have self:=mono.eq_id
 apply Equiv.ext
 intro i
 have eq:=congrFun self (q i)
 simpa only [Equiv.symm_apply_apply,id_eq] using eq.symm
theorem Qog (I:Finset (Fin n)) {e':Fin m ↪o Fin n}
 {q':Equiv.Perm (Fin m)} (size:I.card=m)
 (sel:Selection p (fun i=>i∈I) q e)
 (sel':Selection p (fun i=>i∈I) q' e'):e=e'∧q=q':=by
 have same:e=e':=(Finset.orderEmbOfFin_unique' size sel.mem).trans
  (Finset.orderEmbOfFin_unique' size sel'.mem).symm
 subst e'
 exact ⟨rfl,Qmj sel sel'⟩
theorem Selection.clean (sel:Selection p D q e) :
 (AvoidsPattern q ![2,1,4,3]∧AvoidsPattern q ![4,1,5,2,6,3])↔Clean (values p) D:=by
 rw [Qde]
 have rel:∀ i j,values q i< values q j↔values p (e i)< values p (e j) :=
  fun i j=>sel.rel i j
 constructor
 · intro h
   constructor
   · intro a b c d ab bc cd ba ad dc A B C D'
     obtain ⟨i,rfl⟩:=(sel.indices _).mp A
     obtain ⟨j,rfl⟩:=(sel.indices _).mp B
     obtain ⟨k,rfl⟩:=(sel.indices _).mp C
     obtain ⟨l,rfl⟩:=(sel.indices _).mp D'
     exact h.four i j k l (e.lt_iff_lt.mp ab) (e.lt_iff_lt.mp bc) (e.lt_iff_lt.mp cd)
      ((rel _ _).mpr ba) ((rel _ _).mpr ad) ((rel _ _).mpr dc)
      trivial trivial trivial trivial
   · intro a b c d u v ab bc cd du uv bd dv va ac cu A B C D' U V
     obtain ⟨i,rfl⟩:=(sel.indices _).mp A
     obtain ⟨j,rfl⟩:=(sel.indices _).mp B
     obtain ⟨k,rfl⟩:=(sel.indices _).mp C
     obtain ⟨l,rfl⟩:=(sel.indices _).mp D'
     obtain ⟨o,rfl⟩:=(sel.indices _).mp U
     obtain ⟨t,rfl⟩:=(sel.indices _).mp V
     exact h.six i j k l o t (e.lt_iff_lt.mp ab) (e.lt_iff_lt.mp bc)
      (e.lt_iff_lt.mp cd) (e.lt_iff_lt.mp du) (e.lt_iff_lt.mp uv)
      ((rel _ _).mpr bd) ((rel _ _).mpr dv) ((rel _ _).mpr va)
      ((rel _ _).mpr ac) ((rel _ _).mpr cu) trivial trivial trivial trivial trivial trivial
 · intro h
   constructor
   · intro a b c d ab bc cd ba ad dc _ _ _ _
     exact h.four (e a) (e b) (e c) (e d) (e.strictMono ab) (e.strictMono bc)
      (e.strictMono cd) ((rel _ _).mp ba) ((rel _ _).mp ad) ((rel _ _).mp dc)
      (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _)
   · intro a b c d u v ab bc cd du uv bd dv va ac cu _ _ _ _ _ _
     exact h.six (e a) (e b) (e c) (e d) (e u) (e v) (e.strictMono ab)
      (e.strictMono bc) (e.strictMono cd) (e.strictMono du) (e.strictMono uv)
      ((rel _ _).mp bd) ((rel _ _).mp dv) ((rel _ _).mp va)
      ((rel _ _).mp ac) ((rel _ _).mp cu)
      (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _) (sel.mem _)
def Qhs (p:Equiv.Perm (Fin n)) (s z i:Fin n):Prop :=
 i≤ s∨i=z∨∃ a,a≤ s∧p z< p a∧p a< p i
theorem Qr1 {h s z:Fin n} (u:Frame (values p) h s z) (i:Fin n) :
 Qhs p s z i↔Skeleton (values p) h s z i:=by
 constructor
 · rintro (is'|iz|⟨a,as',za,ai⟩)
   · exact .inl is'
   · exact .inr (.inr iz)
   · exact .inr (.inl (lt_of_le_of_lt (u.first a as' za) ai))
 · rintro (is'|hi|iz)
   · exact .inl is'
   · exact .inr (.inr ⟨h,u.hs.le,u.high,hi⟩)
   · exact .inr (.inl iz)
theorem Qri {s t z i:Fin n} (st:s≤ t) (hi:Qhs p s z i):Qhs p t z i:=by
 rcases hi with is'|iz|⟨a,as',za,ai⟩
 · exact .inl (is'.trans st)
 · exact .inr (.inl iz)
 · exact .inr (.inr ⟨a,as'.trans st,za,ai⟩)
theorem Qoh {s z:Fin m} {t:Fin n} (st:e s≤ t)
 (sel:Selection p (Qhs p t (e z)) q e) (i:Fin m) :
 Qhs q s z i↔Qhs p (e s) (e z) (e i):=by
 constructor
 · rintro (is'|iz|⟨a,as',za,ai⟩)
   · exact .inl (e.monotone is')
   · exact .inr (.inl (congrArg e iz))
   · exact .inr (.inr ⟨e a,e.monotone as',(sel.rel _ _).mp za,(sel.rel _ _).mp ai⟩)
 · rintro (is'|iz|⟨a,as',za,ai⟩)
   · exact .inl (e.le_iff_le.mp is')
   · exact .inr (.inl (e.injective iz))
   · obtain ⟨j,rfl⟩:=(sel.indices a).mp (.inl (as'.trans st))
     exact .inr (.inr ⟨j,e.le_iff_le.mp as',(sel.rel _ _).mpr za,(sel.rel _ _).mpr ai⟩)
theorem Qrf {s z:Fin m} {t:Fin n} (st:e s≤ t)
 (late:Selection p (Qhs p t (e z)) q e)
 (early:Selection q (Qhs q s z) r g) :
 Selection p (Qhs p (e s) (e z)) r
  (OrderEmbedding.ofStrictMono (fun i=>e (g i)) (e.strictMono.comp g.strictMono)):=by
 constructor
 · intro i
   change Qhs p (e s) (e z) i↔∃ j,e (g j)=i
   constructor
   · intro hi
     obtain ⟨a,rfl⟩:=(late.indices i).mp (Qri st hi)
     obtain ⟨b,hb⟩:=(early.indices a).mp ((Qoh st late a).mpr hi)
     exact ⟨b,congrArg e hb⟩
   · rintro ⟨j,rfl⟩
     exact (Qoh st late _).mp (early.mem j)
 · exact fun i j=>(early.rel i j).trans (late.rel _ _)
end SkewGluing
namespace SkewSlots
variable {n:ℕ}
abbrev Perm (n:ℕ):=Equiv.Perm (Fin (n+1))
abbrev top (q:Perm n):=q.symm (Fin.last n)
abbrev bot (q:Perm n):=q.symm 0
def IsCut (q:Perm n) (i:Fin (n+1)):Prop :=
 top q< i∧∀ u v,top q< u→ u< i→ i≤ v→ q v< q u
abbrev Cut (q:Perm n):={i // IsCut q i}
abbrev Slot (q:Perm n):=Option (Cut q)
noncomputable def J (q:Perm n):=Nat.card (Cut q)
def pos (q:Perm n):Slot q→ ℕ
 | none=>n+1
 | some i=>i.val.val
def Qpa (q:Perm n) (x:Slot q):Prop :=
 top q< bot q→ pos q x≤ (bot q).val
abbrev Qdc (q:Perm n):={x // Qpa q x}
theorem Qo0 (q:Perm n) (i:Cut q) (h:top q< bot q) :
 i.val≤ bot q:=by
 by_contra bad
 have rise:=i.property.2 (bot q) i.val h (lt_of_not_ge bad) le_rfl
 simp only [bot,Equiv.apply_symm_apply] at rise
 exact not_lt.mpr (Fin.zero_le _) rise
theorem Qor (q:Perm n) (i:Cut q):Qpa q (some i) :=
 fun h=>Qo0 q i h
theorem Qov (q:Perm n):Qpa q none↔bot q≤ top q:=by
 constructor
 · intro h
   exact le_of_not_gt (fun t=>not_le.mpr (bot q).isLt (h t))
 · intro h t
   exact False.elim (not_lt.mpr h t)
theorem slots (q:Perm n):Nat.card (Slot q)=J q+1:=Finite.card_option
theorem Qlt (q:Perm n) (h:top q< bot q):Nat.card (Qdc q)=J q:=by
 let f:Cut q→ Qdc q:=fun i=>⟨some i,Qor _ i⟩
 have bij:Function.Bijective f:=by
  constructor
  · intro i j e
    exact Option.some.inj (congrArg Subtype.val e)
  · rintro ⟨_|i,hi⟩
    · exact False.elim (not_lt.mpr ((Qov q).mp hi) h)
    · exact ⟨i,rfl⟩
 exact Nat.card_congr (Equiv.ofBijective f bij).symm
theorem Qlx (q:Perm n) (h:bot q≤ top q):Nat.card (Qdc q)=J q+1:=by
 have bij:Function.Bijective (fun i:Qdc q=>i.val) :=
  ⟨Subtype.val_injective,fun x=>⟨⟨x,fun a=>False.elim (not_lt.mpr h a)⟩,rfl⟩⟩
 exact (Nat.card_congr (Equiv.ofBijective _ bij)).trans (slots q)
theorem Qrz (q:Perm n) (r:ℕ) :
 Nat.card (Sym (Slot q) r)=(J q+r).choose r:=by
 rw [Sym.natCard_sym_eq_choose,slots,show J q+1+r-1=J q+r by omega]
theorem Qq9 (q:Perm n) (r j:ℕ) (hj:Nat.card (Qdc q)=j+1) :
 Nat.card (Sym (Qdc q) r)=(j+r).choose r:=by
 rw [Sym.natCard_sym_eq_choose,hj,show j+1+r-1=j+r by omega]
lemma Qer (q:Perm n):top q=bot q↔n=0:=by
 unfold top bot
 rw [q.symm.injective.eq_iff]
 constructor
 · intro e
   exact congrArg Fin.val e
 · intro e
   exact Fin.ext e
lemma Qf9 (q:Perm n) (h:top q=bot q):J q=0:=by
 have hn:=(Qer q).mp h
 have:IsEmpty (Cut q):=⟨fun i=>by
  have g:=i.property.1
  have f:=i.val.isLt
  omega⟩
 exact Finite.card_eq_zero_iff.mpr inferInstance
private lemma count_sum {α:Type} [Fintype α] (P:α→ Prop) [DecidablePred P] :
 (Nat.card {a // P a}:ℤ) =∑a,if P a then (1:ℤ) else 0:=by
 rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
theorem Qnh (C:Perm n→ Prop) (j:ℕ) :
 (Nat.card {q:Perm n // C q∧0< n∧Nat.card (Qdc q)=j+1}:ℤ) =
 (Nat.card {q:Perm n // C q∧J q=j}:ℤ) -
 (Nat.card {q:Perm n // C q∧J q=j∧top q≤ bot q}:ℤ) +
 (Nat.card {q:Perm n // C q∧J q=j+1∧top q≤ bot q}:ℤ):=by
 classical
 rw [count_sum,count_sum,count_sum,count_sum,← Finset.sum_sub_distrib,
  ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun q _=>?_
 rcases lt_trichotomy (top q) (bot q) with h | h | h
 · have hn:0< n:=Nat.pos_of_ne_zero (mt (Qer q).mpr h.ne)
   rw [Qlt q h]
   simp [hn,h.le]
 · have hn:=(Qer q).mp h
   have hj:=Qf9 q h
   have n0:¬ 0< n:=by omega
   simp [hj,h,n0]
 · have hn:0< n:=Nat.pos_of_ne_zero (mt (Qer q).mpr h.ne')
   rw [Qlx q h.le]
   simp [hn,not_le.mpr h]
end SkewSlots
namespace SkewRecurrences
open PowerSeries
abbrev S:=PowerSeries ℤ
def Step (w f:ℕ→ S) (b:S):Prop :=
 ∀ n:ℕ,∃ e:S,b=(∑ i∈Finset.range (n+1),w i*f i)+X^(n+1)*e
lemma Step.scale {w f:ℕ→ S} {b:S} (h:Step w f b) (y:S) :
 Step w (fun i=>y*f i) (y*b):=by
 intro n
 obtain ⟨e,he⟩:=h n
 refine ⟨y*e,?_⟩
 rw [he,mul_add,Finset.mul_sum,mul_left_comm y (X^(n+1))]
 exact congrArg (fun z=>z+X^(n+1)*(y*e))
  (Finset.sum_congr rfl fun i _=>mul_left_comm y (w i) (f i))
lemma Step.coeff_eq {w f g:ℕ→ S} {b c:S}
 (hb:Step w f b) (hc:Step w g c) (hz:∀ i,coeff 0 (w i)=0)
 (n:ℕ) (h:∀ i k,k< n→ coeff k (f i)=coeff k (g i)) :
 coeff n b=coeff n c:=by
 obtain ⟨e,he⟩:=hb n
 obtain ⟨d,hd⟩:=hc n
 rw [he,hd,map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul',
  if_neg (Nat.not_succ_le_self n),if_neg (Nat.not_succ_le_self n),
  map_sum,map_sum,add_zero,add_zero]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [coeff_mul,coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>coeff a (w i)*coeff b (f i)),
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>coeff a (w i)*coeff b (g i))]
 refine Finset.sum_congr rfl fun k hk=>?_
 have hk':=Finset.mem_range.mp hk
 by_cases h0:k=0
 · rw [h0,hz,zero_mul,zero_mul]
 · rw [h i (n-k) (by omega)]
variable (K:ℕ→ ℕ→ S) (T L:ℕ→ S)
 (hz:∀ i,coeff 0 (T i)=0) (hl:∀ i,coeff 0 (L i)=0)
 (last:∀ j,Step T (K j) (K (j+1) 0))
 (first:∀ j l,Step L (fun t=>K (j+t) l) (K j (l+1)-K j l))
include hz hl last first in
theorem Qpx (Y:S) (hY:K 1 0=Y*K 0 0) :
 ∀ j l,K (j+1) l=Y*K j l:=by
 suffices h:∀ n j l:ℕ,coeff n (K (j+1) l)=coeff n (Y*K j l) by
  intro j l
  exact PowerSeries.ext (fun n=>h n j l)
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro j l
   induction l with
   | zero =>
     cases j with
     | zero=>rw [hY]
     | succ j =>
       exact (last (j+1)).coeff_eq ((last j).scale Y) hz n
        (fun i k hk=>ih k hk j i)
   | succ l ihl =>
     have aux:=(first (j+1) l).coeff_eq ((first j l).scale Y) hl n
      (fun i k hk=>by
        rw [show j+1+i=j+i+1 by omega]
        exact ih k hk (j+i) l)
     rw [mul_sub,map_sub,map_sub,ihl] at aux
     exact sub_left_inj.mp aux
include first hl in
theorem vertical (Y Z:S) (hY:∀ j l,K (j+1) l=Y*K j l)
 (hZ:K 0 1=Z*K 0 0):∀ j l,K j (l+1)=Z*K j l:=by
 have start:∀ j,K j 1=Z*K j 0:=by
  intro j
  induction j with
  | zero=>exact hZ
  | succ j ih=>rw [hY,hY j 0,ih,mul_left_comm Y]
 intro j l
 induction l generalizing j with
 | zero=>exact start j
 | succ l ih =>
   have hs:K j (l+1+1)-K j (l+1)=Z*(K j (l+1)-K j l):=by
    apply PowerSeries.ext
    intro n
    apply (first j (l+1)).coeff_eq ((first j l).scale Z) hl n
    intro i k _
    rw [ih (j+i)]
   rw [mul_sub,← ih j] at hs
   exact sub_left_inj.mp hs
end SkewRecurrences
namespace SkewRecurrences
open PowerSeries
lemma Step.unique {w f:ℕ→ S} {b c:S} (hb:Step w f b) (hc:Step w f c) :
 b=c:=by
 apply PowerSeries.ext
 intro n
 obtain ⟨e,he⟩:=hb n
 obtain ⟨d,hd⟩:=hc n
 rw [he,hd,map_add,map_add,coeff_X_pow_mul',coeff_X_pow_mul',
  if_neg (Nat.not_succ_le_self n),if_neg (Nat.not_succ_le_self n)]
lemma Step.tail {f:ℕ→ S} {b:S} (hs:Step (fun _=>1) f b) :
 Step (fun _=>1) (fun i=>f (i+1)) (b-f 0):=by
 intro n
 obtain ⟨e,he⟩:=hs (n+1)
 refine ⟨X*e,?_⟩
 simp only [one_mul] at he ⊢
 rw [he,Finset.sum_range_succ' f (n+1),pow_succ X (n+1)]
 ring
theorem factorization (K:ℕ→ ℕ→ S) (T L B:ℕ→ S) (F H:S)
 (hz:∀ i,coeff 0 (T i)=0) (hl:∀ i,coeff 0 (L i)=0)
 (last:∀ j,Step T (K j) (K (j+1) 0))
 (first:∀ j l,Step L (fun t=>K (j+t) l) (K j (l+1)-K j l))
 (total:Step (fun _=>1) (fun j=>K j 0) H)
 (Qh1:K 0 0=F∧K 0 1=H∧F=1+X*H∧B 0=1)
 (removeMin:∀ j,∃ d,Step T (fun i=>K j (i+1)) d ∧
   B (j+1)=K (j+1) 0-X*d) :
 ∃ Y Z:S,H*Y=H-F∧F*Z=H ∧
   (∀ j l,K j l=F*Y^j*Z^l)∧(∀ j,B j=Y^j):=by
 obtain ⟨k0,k1,fh,b0⟩:=Qh1
 have unitF:IsUnit F:=by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [fh,map_add,map_one,map_mul,constantCoeff_X,zero_mul,add_zero]
  exact isUnit_one
 obtain ⟨Y,hY⟩:=(show F∣K 1 0 from unitF.dvd)
 obtain ⟨Z,hZ⟩:=(show F∣H from unitF.dvd)
 have gy:=Qpx K T L hz hl last first Y (by rw [hY,k0,mul_comm])
 have gz:=vertical K L hl first Y Z gy (by rw [k1,k0,hZ,mul_comm])
 have hy:H*Y=H-F:=by
  have hs:=total.scale Y
  have eq:(fun j=>Y*K j 0)=(fun j=>K (j+1) 0) :=
   funext fun j=>(gy j 0).symm
  change Step (fun _=>1) (fun j=>Y*K j 0) (Y*H) at hs
  rw [eq] at hs
  have ht:=total.tail
  rw [mul_comm,← k0]
  exact hs.unique ht
 have row:∀ j,K j 0=F*Y^j:=by
  intro j
  induction j with
  | zero=>rw [pow_zero,mul_one,k0]
  | succ j ih=>rw [gy,ih,pow_succ]; ring
 have full:∀ j l,K j l=F*Y^j*Z^l:=by
  intro j l
  induction l with
  | zero=>rw [pow_zero,mul_one,row]
  | succ l ih=>rw [gz,ih,pow_succ]; ring
 refine ⟨Y,Z,hy,hZ.symm,full,?_⟩
 intro j
 cases j with
 | zero=>rw [pow_zero,b0]
 | succ j =>
   obtain ⟨d,hd,hb⟩:=removeMin j
   have eq:(fun i=>K j (i+1))=(fun i=>Z*K j i) :=
    funext fun i=>gz j i
   rw [eq] at hd
   have dd:=hd.unique ((last j).scale Z)
   have norm:F-X*(F*Z)=1:=by rw [←hZ,fh]; ring
   rw [hb,dd,row]
   calc
    _=(F-X*(F*Z))*Y^(j+1):=by ring
    _=_:=by rw [norm,one_mul]
def Qo9 {ι:Type} (M:ι→ ℕ→ S) (children:ι→ ℕ→ Finset ι):Prop :=
 ∀ s q n,∃ e:S,M s (q+1)=(∑ u∈children s n,M u q)+X^(n+1)*e
theorem Qr5 {ι:Type} (M:ι→ ℕ→ S) (children:ι→ ℕ→ Finset ι)
 (R:S) (split:Qo9 M children) (one:∀ s,M s 1=R*M s 0) :
 ∀ s q,M s q=M s 0*R^q:=by
 have hstep:∀ q s,M s (q+1)=R*M s q:=by
  intro q
  induction q with
  | zero=>exact one
  | succ q ih =>
    intro s
    apply PowerSeries.ext
    intro n
    obtain ⟨e,he⟩:=split s (q+1) n
    obtain ⟨d,hd⟩:=split s q n
    rw [he,hd,mul_add,mul_left_comm R (X^(n+1)),map_add,map_add,
     coeff_X_pow_mul',coeff_X_pow_mul',if_neg (Nat.not_succ_le_self n),
     if_neg (Nat.not_succ_le_self n),Finset.mul_sum]
    simp only [ih]
 intro s q
 induction q with
 | zero=>rw [pow_zero,mul_one]
 | succ q ih=>rw [hstep,ih,pow_succ]; ring
end SkewRecurrences
namespace LastCode
abbrev P (n:ℕ):=Equiv.Perm (Fin n)
variable {n b k l:ℕ}
def Qb (p:P n) (i:ℕ):ℕ:=if h:i< n then (p ⟨i,h⟩).val else 0
lemma Qd (p:P n) (i:Fin n):Qb p i.val=(p i).val:=dif_pos i.isLt
lemma bound (p:P n) {i:ℕ} (hi:i< n):Qb p i< n:=by
 rw [Qb,dif_pos hi]; exact Fin.isLt _
lemma inj (p:P n) {i j:ℕ} (hi:i< n) (hj:j< n) (eq:Qb p i=Qb p j) :
 i=j:=by
 rw [Qb,dif_pos hi,Qb,dif_pos hj] at eq
 exact congrArg Fin.val (p.injective (Fin.ext eq))
lemma Qew (p:P n) {v:ℕ} (hv:v< n):∃ i,i< n∧Qb p i=v:=by
 obtain ⟨i,hi⟩:=p.surjective ⟨v,hv⟩
 exact ⟨i.val,i.isLt,(Qd p i).trans (congrArg Fin.val hi)⟩
lemma Qg6 {p q:P n} (eq:∀ i,i< n→ Qb p i=Qb q i):p=q:=by
 apply Equiv.ext
 intro i
 exact Fin.ext (by rw [←Qd,← Qd]; exact eq i i.isLt)
lemma realize (f:ℕ→ ℕ) (hb:∀ i,i< n→ f i< n)
 (hi:∀ i j,i< n→ j< n→ f i=f j→ i=j) :
 ∃ p:P n,∀ i,i< n→ Qb p i=f i:=by
 let g:Fin n→ Fin n:=fun i=>⟨f i,hb _ i.isLt⟩
 have h:Function.Injective g :=
  fun i j eq=>Fin.ext (hi _ _ i.isLt j.isLt (congrArg Fin.val eq))
 refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨h,rfl⟩),?_⟩
 intro i hi'
 rw [Qb,dif_pos hi']; rfl
def Qkj (y:P n) (l:ℕ):Prop :=
 ∀ i j,i< j→ j< l→ Qb y i< Qb y j
def LowInc (p:P n) (b t:ℕ):Prop :=
 ∀ i j,i< j→ j< b→ Qb p i≤ t→ Qb p j≤ t→ Qb p i< Qb p j
structure Left (x:P (b+1)) (l:ℕ):Prop where
 Qz:Qb x b=l
 ord:LowInc x b l
structure Right (y:P (l+k+1)):Prop where
 ord:Qkj y l
 hit:∃ a,a≤ k∧Qb y (l+a)=l+k
structure Split (p:P (b+k+1)) (l:ℕ):Prop where
 small:∀ a,a≤ k→ Qb p (b+a)≤ l+k
 hit:∃ a,a≤ k∧Qb p (b+a)=l+k
 ord:LowInc p b (l+k)
def Qb0 (y:P (l+k+1)) (v:ℕ):=if v< l then Qb y v else v+k
structure Join (p:P (b+k+1)) (x:P (b+1)) (y:P (l+k+1)):Prop where
 front:∀ i,i< b→ Qb p i=Qb0 (l:=l) (k:=k) y (Qb x i)
 back:∀ a,a≤ k→ Qb p (b+a)=Qb y (l+a)
variable {p:P (b+k+1)} {x:P (b+1)} {y:P (l+k+1)}
lemma Left.ne (u:Left x l) {i:ℕ} (iB:i< b):Qb x i≠l:=by
 intro e
 have:=inj x (show i< b+1 by omega) (show b< b+1 by omega) (e.trans u.Qz.symm)
 omega
lemma Right.low (v:Right (l:=l) (k:=k) y) {i:ℕ} (il:i< l):Qb y i< l+k:=by
 obtain ⟨a,ak,ha⟩:=v.hit
 have hy:=bound y (show i< l+k+1 by omega)
 by_contra bad
 have:=inj y (show i< l+k+1 by omega) (show l+a< l+k+1 by omega) (by omega)
 omega
lemma Right.mono (v:Right (l:=l) (k:=k) y) :
 StrictMono (Qb0 (l:=l) (k:=k) y):=by
 intro i j ij
 unfold Qb0
 by_cases h:j< l
 · rw [if_pos h,if_pos (show i< l by omega)]
   exact v.ord i j ij h
 rw [if_neg h]
 split
 · rename_i il
   have:=v.low il
   omega
 · omega
lemma Qm3 (f:ℕ→ ℕ) (sm:∀ a,a≤ k→ f a≤ l+k)
 (one:∀ i j,i≤ k→ j≤ k→ f i=f j→ i=j) :
 ∃ y:P (l+k+1),Qkj y l∧∀ a,a≤ k→ Qb y (l+a)=f a:=by
 let U:=(Finset.range (k+1)).image f
 let V:=Finset.range (l+k+1) \ U
 have sub:U⊆Finset.range (l+k+1):=by
  intro i hi
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (sm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
 have cu:U.card=k+1:=by
  refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range _)
  exact fun i hi j hj e=>one _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
   (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) e
 have cv:V.card=l:=by
  unfold V
  rw [Finset.card_sdiff_of_subset sub,Finset.card_range,cu]; omega
 let e:=V.orderEmbOfFin cv
 let g:=fun i:ℕ=>if h:i< l then e ⟨i,h⟩ else f (i-l)
 have lo:∀ i,i< l→ g i∈V:=by
  intro i h
  unfold g; rw [dif_pos h]; exact V.orderEmbOfFin_mem cv _
 have ord:∀ i j,i< j→ j< l→ g i< g j:=by
  intro i j ij jl
  unfold g; rw [dif_pos jl,dif_pos (show i< l by omega)]
  exact e.strictMono ij
 have hi:∀ i,l≤ i→ i< l+k+1→ g i∈U:=by
  intro i li h
  exact Finset.mem_image.mpr ⟨i-l,Finset.mem_range.mpr (by omega),by simp [g,not_lt.mpr li]⟩
 have hb:∀ i,i< l+k+1→ g i< l+k+1:=by
  intro i h
  apply Finset.mem_range.mp
  rcases lt_or_ge i l with a|a
  · exact (Finset.mem_sdiff.mp (lo i a)).1
  · exact sub (hi i a h)
 have sep:∀ i j,i< j→ j< l+k+1→ g i≠g j:=by
  intro i j ij jn eq
  by_cases jl:j< l
  · exact (ord i j ij jl).ne eq
  by_cases il:i< l
  · exact (Finset.mem_sdiff.mp (lo i il)).2 (eq.symm ▸ hi j (by omega) jn)
  unfold g at eq
  rw [dif_neg il,dif_neg jl] at eq
  have:=one (i-l) (j-l) (by omega) (by omega) eq
  omega
 obtain ⟨y,hy⟩:=realize g hb (by
  intro i j hi' hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (sep i j h hj eq)
  · exact h
  · exact False.elim (sep j i h hi' eq.symm))
 refine ⟨y,?_,?_⟩
 · intro i j ij jl
   rw [hy i (by omega),hy j (by omega)]
   exact ord i j ij jl
 · intro a ak
   rw [hy _ (by omega)]
   simp [g]
lemma right_unique {y':P (l+k+1)} (hy:Qkj y l) (hy':Qkj y' l)
 (eq:∀ a,a≤ k→ Qb y (l+a)=Qb y' (l+a)):y=y':=by
 have tail:∀ i,l≤ i→ i< l+k+1→ Qb y i=Qb y' i:=by
  intro i li ih
  simpa only [Nat.add_sub_of_le li] using eq (i-l) (by omega)
 apply Qg6
 intro i
 induction i using Nat.strong_induction_on with
 | h i prev =>
   intro hin
   by_cases il:i< l
   · obtain ⟨j,jn,hj⟩:=Qew y' (bound y hin)
     obtain ⟨a,an,ha⟩:=Qew y (bound y' hin)
     have ji:¬j< i:=fun ji =>
      ji.ne (inj y jn hin ((prev j ji jn).trans hj))
     have ai:¬a< i:=fun ai =>
      ai.ne (inj y' an hin ((prev a ai an).symm.trans ha))
     have jl:j< l:=lt_of_not_ge (fun lj =>
      (ne_of_lt (lt_of_lt_of_le il lj)) (inj y hin jn (hj.symm.trans (tail j lj jn).symm)))
     have al:a< l:=lt_of_not_ge (fun la =>
      (ne_of_lt (lt_of_lt_of_le il la)) (inj y' hin an (ha.symm.trans (tail a la an))))
     by_cases ij:i=j
     · subst j; exact hj.symm
     by_cases ia:i=a
     · subst a; exact ha
     have:=hy' i j (by omega) jl
     have:=hy i a (by omega) al
     omega
   · exact tail i (by omega) hin
lemma Join.Qlj (j:Join p x y) (u:Left x l) (v:Right y):Split p l:=by
 have Qz:Qb0 y l=l+k:=by simp [Qb0]
 constructor
 · intro a ak
   rw [j.back a ak]
   exact Nat.le_of_lt_succ (bound y (by omega))
 · obtain ⟨a,ak,ha⟩:=v.hit
   exact ⟨a,ak,(j.back a ak).trans ha⟩
 · intro i r ir rb h1 h2
   rw [j.front i (by omega)] at h1 ⊢
   rw [j.front r rb] at h2 ⊢
   exact v.mono (u.ord i r ir rb (v.mono.le_iff_le.mp (h1.trans_eq Qz.symm))
    (v.mono.le_iff_le.mp (h2.trans_eq Qz.symm)))
lemma combine (u:Left x l) (v:Right y) :
 ∃ p:P (b+k+1),Join p x y:=by
 let g (i:ℕ):=if i< b then Qb0 y (Qb x i) else Qb y (l+(i-b))
 have sep:∀ i a,i< b→ a≤ k→ Qb0 y (Qb x i)≠Qb y (l+a):=by
  intro i a ib ak
  have ne:=u.ne ib
  unfold Qb0
  split
  · rename_i il
    intro he
    have:=inj y (show Qb x i< l+k+1 by omega) (show l+a< l+k+1 by omega) he
    omega
  · have:=bound y (show l+a< l+k+1 by omega)
    omega
 have lb:l< b+1:=u.Qz ▸ bound x (show b< b+1 by omega)
 have hb:∀ i,i< b+k+1→ g i< b+k+1:=by
  intro i ir
  unfold g
  split
  · rename_i ib
    have:=bound x (show i< b+1 by omega)
    unfold Qb0
    split
    · rename_i il
      have:=v.low il
      omega
    · omega
  · have:=bound y (show l+(i-b)< l+k+1 by omega)
    omega
 obtain ⟨p,hp⟩:=realize g hb (by
  intro i r hi hr eq
  unfold g at eq
  split at eq<;> split at eq
  · exact inj x (by omega) (by omega) (v.mono.injective eq)
  · exact False.elim (sep i (r-b) (by omega) (by omega) eq)
  · exact False.elim (sep r (i-b) (by omega) (by omega) eq.symm)
  · have:=inj y (show l+(i-b)< l+k+1 by omega) (show l+(r-b)< l+k+1 by omega) eq
    omega)
 refine ⟨p,?_,?_⟩
 · intro i ib
   rw [hp _ (by omega)]
   simp [g,ib]
 · intro a ak
   rw [hp _ (by omega)]
   simp [g]
lemma Join.unique (j:Join p x y) {p':P (b+k+1)} (j':Join p' x y):p=p':=by
 apply Qg6
 intro i h
 by_cases ib:i< b
 · rw [j.front _ ib,j'.front _ ib]
 · have e:=(j.back (i-b) (by omega)).trans (j'.back (i-b) (by omega)).symm
   simpa only [Nat.add_sub_of_le (show b≤ i by omega)] using e
lemma Join.Qmk (j:Join p x y) (u:Left x l) (v:Right y)
 {x':P (b+1)} {y':P (l+k+1)} (j':Join p x' y') (u':Left x' l) (v':Right y') :
 x=x'∧y=y':=by
 have ey:=right_unique v.ord v'.ord (fun a h=>(j.back a h).symm.trans (j'.back a h))
 subst y'
 refine ⟨Qg6 ?_,rfl⟩
 intro i hi
 by_cases h:i< b
 · exact v.mono.injective ((j.front i h).symm.trans (j'.front i h))
 · have:i=b:=by omega
   subst i; rw [u.Qz,u'.Qz]
lemma Qmz (D:Split p l) :
 ∃ (x:P (b+1)) (y:P (l+k+1)),Left x l∧Right y∧Join p x y:=by
 obtain ⟨y,ord,back⟩:=Qm3 (fun a=>Qb p (b+a)) D.small (by
  intro i j hi hj h
  exact Nat.add_left_cancel (inj p (show b+i< b+k+1 by omega)
   (show b+j< b+k+1 by omega) h))
 obtain ⟨a,ak,ha⟩:=D.hit
 have lb:l≤ b:=by
  have:=bound p (show b+a< b+k+1 by omega)
  omega
 have v:Right y:=⟨ord,a,ak,(back a ak).trans ha⟩
 have pre:∀ i,i< b→ ∃ r,r< b+1∧r≠l∧Qb0 y r=Qb p i:=by
  intro i ib
  by_cases low:Qb p i≤ l+k
  · obtain ⟨r,rn,hr⟩:=Qew y (Nat.lt_succ_of_le low)
    have rl:r< l:=by
     by_contra bad
     have aux:=back (r-l) (by omega)
     rw [Nat.add_sub_of_le (show l≤ r by omega)] at aux
     have:=inj p (show i< b+k+1 by omega) (show b+(r-l)<b+k+1 by omega)
      (hr.symm.trans aux)
     omega
    exact ⟨r,by omega,by omega,by simp [Qb0,rl,hr]⟩
  · have:=bound p (show i< b+k+1 by omega)
    refine ⟨Qb p i-k,by omega,by omega,?_⟩
    rw [Qb0,if_neg (by omega)]
    omega
 let g:=fun i:ℕ=>if h:i< b then (pre i h).choose else l
 have Qz:g b=l:=by simp [g]
 have front:∀ i,i< b→ g i< b+1∧g i≠l∧Qb0 y (g i)=Qb p i:=by
  intro i hi
  simp only [g,dif_pos hi]; exact (pre i hi).choose_spec
 have bn:∀ i,i< b+1→ g i< b+1:=by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact (front _ h).1
  · omega
 obtain ⟨x,hx⟩:=realize g bn (by
  intro i j hi hj he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl <;>
   rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|e
  · apply inj p (show i< b+k+1 by omega) (show j< b+k+1 by omega)
    rw [←(front i h).2.2,← (front j h').2.2,he]
  · subst j
    exact False.elim ((front i h).2.1 (he.trans Qz))
  · exact False.elim ((front j h').2.1 (he.symm.trans Qz))
  · exact e.symm)
 have j:Join p x y:=by
  refine ⟨?_,fun i hi=>(back i hi).symm⟩
  intro i hi
  rw [hx i (by omega)]
  exact (front i hi).2.2.symm
 refine ⟨x,y,⟨(hx b (by omega)).trans Qz,?_⟩,v,j⟩
 intro i r ir rb il rl
 have t:Qb0 y l=l+k:=by simp [Qb0]
 apply v.mono.lt_iff_lt.mp
 rw [←j.front i (by omega),← j.front r rb]
 apply D.ord i r ir rb
 · rw [j.front i (by omega),← t]; exact v.mono.monotone il
 · rw [j.front r rb,← t]; exact v.mono.monotone rl
end LastCode
namespace LastCode
open SkewGluing
open OMA.S_oeis_a022558 (AvoidsPattern)
variable {n b k l m:ℕ} {p:P (b+k+1)} {x:P (b+1)} {y:P (l+k+1)}
def Valid (q:P n):Prop :=
 AvoidsPattern q ![2,1,4,3]∧AvoidsPattern q ![4,1,5,2,6,3]
def Qbz (q:P n) (m:ℕ):Prop:=m< n∧Qb q m+1=n
def Qft (q:P n) (m b t:ℕ):Prop :=
 ∀ i,m≤ i→ i< b→ t< Qb q i
lemma Qc6 {q:P n} {m m':ℕ} (u:Qbz q m) (v:Qbz q m'):m=m' :=
 inj q u.1 v.1 (by have:=u.2; have:=v.2; omega)
lemma Join.Qpy (j:Join p x y) (v:Right y) {i r:ℕ}
 (ib:i< b) (rb:r< b) :
 Qb p i< Qb p r↔Qb x i< Qb x r:=by
 rw [j.front i ib,j.front r rb]
 exact v.mono.lt_iff_lt
lemma Join.Qb7 (j:Join p x y) (v:Right y) :
 Qft p m b (l+k)↔Qft x m b l:=by
 have Qz:Qb0 y l=l+k:=by simp [Qb0]
 unfold Qft
 exact forall_congr' fun i=>imp_congr_right fun _=>imp_congr_right fun ib=>by
  rw [j.front i ib,← Qz]
  exact v.mono.lt_iff_lt
lemma Join.peak (j:Join p x y) (v:Right y) (mb:m< b) (lb:l< b) :
 Qbz p m↔Qbz x m:=by
 have hv:=v.mono.injective
 have h:Qb0 y b=b+k:=by simp [Qb0,not_lt.mpr lb.le]
 unfold Qbz
 rw [j.front m mb]
 have eq:Qb0 y (Qb x m)=b+k↔Qb x m=b:=by
  rw [←h]; exact hv.eq_iff
 omega
lemma Join.Qos (j:Join p x y) (u:Left x l) (v:Right y)
 {z:Fin (b+k+1)} (bz:b≤ z.val) (zt:(p z).val=l+k) :
 ∃ e,Selection p (fun i=>i.val< b∨i=z) x e:=by
 let f (i:Fin (b+1)):Fin (b+k+1):=if h:i.val< b then ⟨i.val,by omega⟩ else z
 have mono:StrictMono f:=by
  intro i r ir
  unfold f
  split<;> split<;> simp only [Fin.lt_def]<;> omega
 have val:∀ i:Fin (b+1),(p (f i)).val=Qb0 y (x i).val:=by
  intro i
  unfold f
  split
  · rename_i ib
    rw [←Qd,← Qd x]
    exact j.front i.val ib
  · have h:i.val=b:=by omega
    rw [zt,← Qd x,h,u.Qz]
    simp [Qb0]
 refine ⟨OrderEmbedding.ofStrictMono f mono,?_,?_⟩
 · intro i
   change (i.val< b∨i=z)↔∃ r,f r=i
   constructor
   · rintro (h|rfl)
     · exact ⟨⟨i.val,by omega⟩,by simp [f,h]⟩
     · exact ⟨Fin.last b,by simp [f]⟩
   · rintro ⟨r,rfl⟩
     unfold f; split<;> simp_all only [or_true,true_or,eq_self]
 · intro i r
   change (x i).val< (x r).val↔(p (f i)).val< (p (f r)).val
   rw [val,val]
   exact v.mono.lt_iff_lt.symm
lemma Join.Qnr (j:Join p x y) (u:Left x l) (v:Right y) :
 ∃ e,Selection p (fun i=>(p i).val≤ l+k) y e:=by
 have lb:l< b+1:=u.Qz ▸ bound x (show b< b+1 by omega)
 let f (i:Fin (l+k+1)):=p.symm ⟨(y i).val,by omega⟩
 have val:∀ i,(p (f i)).val=(y i).val:=by
  intro i; simp [f]
 have back:∀ i:Fin (l+k+1),l≤ i.val→ (f i).val=b+(i.val-l):=by
  intro i li
  have eq:=j.back (i.val-l) (by omega)
  rw [Nat.add_sub_of_le li,Qd] at eq
  exact inj p (f i).isLt (by omega) ((Qd p _).trans ((val i).trans eq.symm))
 have pre:∀ i:Fin (l+k+1),i.val< l→ (f i).val< b:=by
  intro i il
  by_contra h
  have eq:=j.back ((f i).val-b) (by omega)
  rw [Nat.add_sub_of_le (show b≤ (f i).val by omega),Qd,val] at eq
  have:=inj y i.isLt (by omega) ((Qd y i).trans eq)
  omega
 have mono:StrictMono f:=by
  intro i r ir
  by_cases hi:i.val< l
  · by_cases hr:r.val< l
    · have lt:=v.ord _ _ ir hr
      rw [Qd,Qd] at lt
      have ne:f i≠f r:=by
       intro e
       rw [←val,← val,e] at lt
       omega
      by_contra bad
      have lt':=(j.Qlj u v).ord (f r).val (f i).val (by omega) (pre i hi)
       (by rw [Qd,val]; omega) (by rw [Qd,val]; omega)
      rw [Qd,Qd,val,val] at lt'
      omega
    · have:=pre i hi
      have:=back r (by omega)
      omega
  · have:=back i (by omega)
    have:=back r (by omega)
    omega
 refine ⟨OrderEmbedding.ofStrictMono f mono,?_,?_⟩
 · intro i
   change (p i).val≤ l+k↔∃ r,f r=i
   constructor
   · intro hi
     obtain ⟨r,hr⟩:=y.surjective ⟨(p i).val,by omega⟩
     exact ⟨r,p.injective (Fin.ext ((val r).trans (congrArg Fin.val hr)))⟩
   · rintro ⟨r,rfl⟩
     rw [val]; omega
 · intro i r
   change (y i).val< (y r).val↔(p (f i)).val< (p (f r)).val
   rw [val,val]
lemma Qla {a:ℕ} (mb:m< b) (ak:a≤ k) (ha:Qb p (b+a)=l+k)
 (sm:∀ i,i≤ k→ Qb p (b+i)≤ l+k) (Qb7:Qft p m b (l+k)) :
 Block (values p) ⟨m,by omega⟩ ⟨b,by omega⟩ ⟨b+a,by omega⟩:=by
 constructor
 · exact fun i r e=>p.injective (Fin.ext e)
 · exact mb
 · exact Nat.le_add_right b a
 · intro i hi
   have eq:=sm (i.val-b) (by omega)
   rw [Nat.add_sub_of_le (show b≤ i.val from hi),Qd,← ha] at eq
   rw [Qb,dif_pos (show b+a< b+k+1 by omega)] at eq
   exact eq
 · intro i mi ib
   have eq:=Qb7 i.val mi ib
   rw [Qd,← ha,Qb,dif_pos (show b+a< b+k+1 by omega)] at eq
   exact eq
theorem Qne (good:Valid p) {a:ℕ} (mb:m< b) (ak:a≤ k)
 (ha:Qb p (b+a)=l+k) (sm:∀ i,i≤ k→ Qb p (b+i)≤ l+k)
 (Qb7:Qft p m b (l+k)):LowInc p b (l+k):=by
 have ord:=((Qmd (Qla mb ak ha sm Qb7)).mp ((Qde p).mp good)).1
 intro i r ir rb il rl
 rw [Qb,dif_pos (show i< b+k+1 by omega)] at il ⊢
 rw [Qb,dif_pos (show r< b+k+1 by omega)] at rl ⊢
 rw [Qb,dif_pos (show b+a< b+k+1 by omega)] at ha
 rw [←ha] at il rl
 exact ord ⟨i,by omega⟩ ⟨r,by omega⟩ ir rb il rl
theorem Join.avoid (j:Join p x y) (u:Left x l) (v:Right y)
 (mb:m< b) (Qb7:Qft p m b (l+k)) :
 Valid p↔Valid x∧Valid y:=by
 have D:=j.Qlj u v
 obtain ⟨a,ak,ha⟩:=D.hit
 have block:=Qla mb ak ha D.small Qb7
 let z:Fin (b+k+1):=⟨b+a,by omega⟩
 have hv:(p z).val=l+k:=(Qd p z).symm.trans ha
 obtain ⟨_,hx⟩:=j.Qos u v (z:=z) (by unfold z; simp) hv
 obtain ⟨_,hy⟩:=j.Qnr u v
 have ord:Qhb (values p) ⟨b,by omega⟩ z:=by
  intro i r ir rb il rl
  unfold values at *
  rw [hv] at il rl
  simpa only [Qd] using D.ord i.val r.val ir rb
   (by rw [Qd]; exact il) (by rw [Qd]; exact rl)
 unfold Valid
 rw [Qde p,Qmd block,hx.clean,hy.clean]
 change (Qhb (values p) ⟨b,by omega⟩ z∧_ ∧
  Clean (values p) (fun i=>(p i).val≤ (p z).val))↔_
 rw [hv,and_iff_right ord]
 rfl
def Cut (q:P n) (a b i:ℕ):Prop :=
 a≤ i∧i< b∧∀ r s,a≤ r→ r< i→ i≤ s→ s< b→ Qb q s< Qb q r
open scoped Classical in
noncomputable def slots (q:P n) (a b:ℕ):Finset ℕ :=
 (Finset.range b).filter (Cut q a b)
lemma Qm {q:P n} {a d i:ℕ}:i∈slots q a d↔Cut q a d i:=by
 classical
 simp only [slots,Finset.mem_filter,Finset.mem_range]
 exact ⟨And.right,fun h=>⟨h.2.1,h⟩⟩
lemma Join.Qr3 (j:Join p x y) (v:Right y) (a:ℕ) :
 slots p a b=slots x a b:=by
 ext i
 rw [Qm,Qm]
 unfold Cut
 refine and_congr_right fun _=>and_congr_right fun ib=>?_
 exact forall_congr' fun r=>forall_congr' fun s =>
  imp_congr_right fun _=>imp_congr_right fun ri =>
   imp_congr_right fun _=>imp_congr_right fun sb=>j.Qpy v sb (lt_trans ri ib)
def Qd6 (q:P n) (start length:ℕ) (i:Fin length):=Qb q (start+i.val)
lemma Join.Qpe (j:Join p x y):Qd6 p b (k+1)=Qd6 y l (k+1) :=
 funext fun i=>j.back _ (Nat.le_of_lt_succ i.isLt)
def Qf5 (q:P n) (b t r:ℕ):Prop :=
 ∃ m,m< b∧Qbz q m∧Qft q m b t∧(slots q (m+1) b).card=r
lemma Join.segment (j:Join p x y) (v:Right y) (lb:l< b) (r:ℕ) :
 Qf5 p b (l+k) r↔Qf5 x b l r:=by
 unfold Qf5
 refine exists_congr fun m=>and_congr_right fun mb=>?_
 rw [j.peak v mb lb,j.Qb7 v,j.Qr3 v]
def K (x:P (b+1)) (l r:ℕ):Prop:=Left x l∧Qf5 x b l r∧Valid x
def T (y:P (l+k+1)) (W:(Fin (k+1)→ ℕ)→ Prop):Prop :=
 Right y∧W (Qd6 y l (k+1))∧Valid y
def Qhj (p:P (b+k+1)) (l r:ℕ) (W:(Fin (k+1)→ ℕ)→ Prop):Prop :=
 Valid p∧Qf5 p b (l+k) r ∧
 (∀ a,a≤ k→ Qb p (b+a)≤ l+k) ∧
 (∃ a,a≤ k∧Qb p (b+a)=l+k)∧W (Qd6 p b (k+1))
variable {r:ℕ} {W:(Fin (k+1)→ ℕ)→ Prop}
theorem Join.factor (j:Join p x y) (u:Left x l) (v:Right y) (lb:l< b) :
 Qhj p l r W↔K x l r∧T y W:=by
 have raw:=j.Qlj u v
 constructor
 · rintro ⟨good,seg,_,_,test⟩
   have seg':=(j.segment v lb r).mp seg
   obtain ⟨m,mb,_,Qb7,_⟩:=seg
   obtain ⟨cx,cy⟩:=(j.avoid u v mb Qb7).mp good
   exact ⟨⟨u,seg',cx⟩,⟨v,j.Qpe ▸ test,cy⟩⟩
 · rintro ⟨⟨_,seg,cx⟩,⟨_,test,cy⟩⟩
   have seg':=(j.segment v lb r).mpr seg
   refine ⟨?_,seg',raw.small,raw.hit,j.Qpe.symm ▸ test⟩
   obtain ⟨m,mb,_,Qb7,_⟩:=seg'
   exact (j.avoid u v mb Qb7).mpr ⟨cx,cy⟩
theorem Qhj.raw (h:Qhj p l r W):Split p l:=by
 obtain ⟨good,⟨m,mb,_,Qb7,_⟩,sm,hit,_⟩:=h
 obtain ⟨a,ak,ha⟩:=hit
 exact ⟨sm,⟨a,ak,ha⟩,Qne good mb ak ha sm Qb7⟩
abbrev Pair (b k l r:ℕ) (W:(Fin (k+1)→ ℕ)→ Prop) :=
 {x:P (b+1) // K x l r} × {y:P (l+k+1) // T y W}
theorem Qnn (lb:l< b) (a:Pair b k l r W) :
 ∃ p:{p:P (b+k+1) // Qhj p l r W},Join p.val a.1.val a.2.val:=by
 obtain ⟨p,j⟩:=combine a.1.property.1 a.2.property.1
 exact ⟨⟨p,(j.factor a.1.property.1 a.2.property.1 lb).mpr ⟨a.1.property,a.2.property⟩⟩,j⟩
noncomputable def Qo5 (lb:l< b) (r k:ℕ) (W:(Fin (k+1)→ ℕ)→ Prop) :
 Pair b k l r W ≃ {p:P (b+k+1) // Qhj p l r W}:=by
 let f:=fun a:Pair b k l r W=>(Qnn lb a).choose
 have spec:∀ a,Join (f a).val a.1.val a.2.val:=fun a=>(Qnn lb a).choose_spec
 refine Equiv.ofBijective f ⟨?_,?_⟩
 · intro a a' e
   have j:=spec a'
   rw [←e] at j
   obtain ⟨h1,h2⟩:=(spec a).Qmk a.1.property.1 a.2.property.1 j
    a'.1.property.1 a'.2.property.1
   exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
 · intro p
   obtain ⟨x,y,u,v,j⟩:=Qmz p.property.raw
   have eq:=(j.factor u v lb).mp p.property
   let a:Pair b k l r W:=(⟨x,eq.1⟩,⟨y,eq.2⟩)
   exact ⟨a,Subtype.ext ((spec a).unique j)⟩
theorem Qnl (lb:l< b) (r k:ℕ) (W:(Fin (k+1)→ ℕ)→ Prop) :
 Nat.card {p:P (b+k+1) // Qhj p l r W} =
  Nat.card {x:P (b+1) // K x l r}*Nat.card {y:P (l+k+1) // T y W}:=by
 rw [←Nat.card_congr (Qo5 lb r k W)]
 exact Nat.card_prod _ _
end LastCode
namespace LastCode
variable {n b a i r l t k:ℕ} {p:P n} {flag:Bool}
lemma Cut.Qdp (cb:Cut p a n b) (ib:i< b) :
 Cut p a n i↔Cut p a b i:=by
 obtain ⟨ab,bn,sep⟩:=cb
 constructor
 · rintro ⟨ai,_,h⟩
   exact ⟨ai,ib,fun x y ax xi iy yb=>h x y ax xi iy (lt_trans yb bn)⟩
 · rintro ⟨ai,_,h⟩
   refine ⟨ai,lt_trans ib bn,?_⟩
   intro x y ax xi iy yn
   rcases lt_or_ge y b with yb|yb
   · exact h x y ax xi iy yb
   · exact sep x y ax (lt_trans xi ib) yb yn
lemma Cut.after (cb:Cut p a n b) (bi:b< i) :
 Cut p a n i↔Cut p b n i:=by
 obtain ⟨ab,_,sep⟩:=cb
 constructor
 · rintro ⟨_,inn,h⟩
   exact ⟨bi.le,inn,fun x y bx xi iy yn=>h x y (ab.trans bx) xi iy yn⟩
 · rintro ⟨_,inn,h⟩
   refine ⟨ab.trans bi.le,inn,?_⟩
   intro x y ax xi iy yn
   rcases lt_or_ge x b with xb|xb
   · exact sep x y ax xb (bi.le.trans iy) yn
   · exact h x y xb xi iy yn
def Atom (p:P n) (b:ℕ):Prop:=∀ i,b< i→ ¬Cut p b n i
def Last (p:P n) (a b:ℕ):Prop:=Cut p a n b∧Atom p b
lemma Last.Qkd (h:Last p a b) (hi:Cut p a n i):i≤ b :=
 le_of_not_gt fun bi=>h.2 i bi ((h.1.after bi).mp hi)
lemma Last.count (h:Last p a b) :
 (slots p a n).card=(slots p a b).card+1:=by
 have eq:slots p a n=insert b (slots p a b):=by
  ext i
  rw [Finset.mem_insert,Qm,Qm]
  constructor
  · intro hi
    rcases (h.Qkd hi).eq_or_lt with e|ib
    · exact .inl e
    · exact .inr ((h.1.Qdp ib).mp hi)
  · rintro (rfl|hi)
    · exact h.1
    · exact (h.1.Qdp hi.2.1).mpr hi
 rw [eq,Finset.card_insert_of_notMem]
 exact fun hi=>(lt_irrefl b) (Qm.mp hi).2.1
lemma Qqj (h:0< (slots p a n).card):∃ b,Last p a b:=by
 have ex:=Finset.card_pos.mp h
 let b:=(slots p a n).max' ex
 have cut:Cut p a n b:=Qm.mp (Finset.max'_mem _ _)
 refine ⟨b,cut,?_⟩
 intro i bi hi
 exact not_le.mpr bi (Finset.le_max' _ i (Qm.mpr ((cut.after bi).mpr hi)))
def Qdz (p:P n) (a:ℕ) (flag:Bool):Prop :=
 flag=true→ ∃ i,a≤ i∧i< n∧Qb p i=0
lemma Cut.Qoj (cb:Cut p a n b):Qdz p a flag↔Qdz p b flag:=by
 constructor
 · intro h f
   obtain ⟨i,ai,inn,hi⟩:=h f
   refine ⟨i,?_,inn,hi⟩
   by_contra bad
   have:=cb.2.2 i b ai (by omega) le_rfl cb.2.1
   omega
 · intro h f
   obtain ⟨i,bi,inn,hi⟩:=h f
   exact ⟨i,cb.1.trans bi,inn,hi⟩
def Class (p:P n) (r:ℕ) (flag:Bool):Prop :=
 Valid p∧∃ m,Qbz p m∧(slots p (m+1) n).card=r∧Qdz p (m+1) flag
def Qjd (p:P n) (b r:ℕ) (flag:Bool):Prop :=
 Valid p∧∃ m,Qbz p m∧Last p (m+1) b ∧
  (slots p (m+1) b).card=r∧Qdz p b flag
theorem Qmq:Class p (r+1) flag↔∃ b,b< n∧Qjd p b r flag:=by
 constructor
 · rintro ⟨good,m,mx,card,mt⟩
   obtain ⟨b,h⟩:=Qqj (show 0< (slots p (m+1) n).card by omega)
   have cnt:=h.count
   exact ⟨b,h.1.2.1,good,m,mx,h,by omega,h.1.Qoj.mp mt⟩
 · rintro ⟨b,_,good,m,mx,h,cnt,mt⟩
   exact ⟨good,m,mx,by rw [h.count,cnt],h.1.Qoj.mpr mt⟩
lemma Qjd.unique {d:ℕ} (hb:Qjd p b r flag) (hd:Qjd p d r flag):b=d:=by
 obtain ⟨_,m,mx,lb,_⟩:=hb
 obtain ⟨_,s,sx,ld,_⟩:=hd
 have:=Qc6 mx sx
 subst s
 exact le_antisymm (ld.Qkd lb.1) (lb.Qkd ld.1)
structure Maximum (p:P n) (b t:ℕ):Prop where
 all:∀ i,b≤ i→ i< n→ Qb p i≤ t
 hit:∃ i,b≤ i∧i< n∧Qb p i=t
lemma Maximum.unique {t':ℕ} (u:Maximum p b t) (v:Maximum p b t'):t=t':=by
 obtain ⟨i,bi,inn,hi⟩:=u.hit
 obtain ⟨j,bj,jn,hj⟩:=v.hit
 have:=u.all j bj jn
 have:=v.all i bi inn
 omega
lemma Maximum.size (u:Maximum p b t):n-b≤ t+1:=by
 let f:Fin (n-b)→ Fin (t+1):=fun i =>
  ⟨Qb p (b+i.val),Nat.lt_succ_of_le (u.all _ (by omega) (by omega))⟩
 have hf:Function.Injective f:=by
  intro i j eq
  have val:Qb p (b+i.val)=Qb p (b+j.val):=congrArg Fin.val eq
  exact Fin.ext (Nat.add_left_cancel (inj p (by omega) (by omega) val))
 simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
lemma Qpq (p:P n) (bn:b< n):∃ t,Maximum p b t:=by
 let I:=(Finset.range n).filter fun i=>b≤ i
 have mb:b∈I:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bn,le_rfl⟩
 obtain ⟨i,hi,top⟩:=I.exists_max_image (Qb p) ⟨b,mb⟩
 obtain ⟨inn,bi⟩:=Finset.mem_filter.mp hi
 exact ⟨Qb p i,fun j bj jn=>top j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jn,bj⟩),
  i,bi,Finset.mem_range.mp inn,rfl⟩
def Qf7 (p:P n) (b l r:ℕ) (flag:Bool):Prop :=
 Qjd p b r flag∧Maximum p b (l+(n-(b+1)))
theorem Qmp:Qjd p b r flag↔∃ l,l< b∧Qf7 p b l r flag:=by
 constructor
 · intro h
   obtain ⟨_,m,⟨mn,mx⟩,last,_⟩:=id h
   have bn:=last.1.2.1
   have mb:=last.1.1
   obtain ⟨t,u⟩:=Qpq p bn
   have size:=u.size
   obtain ⟨i,bi,inn,hi⟩:=u.hit
   have ne:m≠i:=by omega
   have different:Qb p m≠Qb p i:=fun e=>ne (inj p mn inn e)
   have:=bound p inn
   refine ⟨t-(n-(b+1)),by omega,h,?_⟩
   rwa [Nat.sub_add_cancel (show n-(b+1)≤ t by omega)]
 · rintro ⟨_,_,h,_⟩
   exact h
lemma Qf7.unique {l':ℕ} (u:Qf7 p b l r flag) (v:Qf7 p b l' r flag) :
 l=l':=Nat.add_right_cancel (u.2.unique v.2)
def Qcf (flag:Bool) (w:Fin (k+1)→ ℕ):Prop :=
 (∀ i:Fin (k+1),0< i.val→ ¬∀ u v:Fin (k+1),u< i→ i≤ v→ w v< w u) ∧
 (flag=true→ ∃ i,w i=0)
lemma Qkm {p:P (b+k+1)} :
 Qcf flag (Qd6 p b (k+1))↔Atom p b∧Qdz p b flag:=by
 unfold Qcf Qd6 Atom Qdz
 constructor
 · rintro ⟨hw,hm⟩
   constructor
   · intro i bi cut
     have inn:=cut.2.1
     apply hw ⟨i-b,by omega⟩ (by simp;omega)
     intro u v ui iv
     change u.val< i-b at ui
     change i-b≤ v.val at iv
     exact cut.2.2 (b+u.val) (b+v.val) (by omega) (by omega) (by omega) (by omega)
   · intro f
     obtain ⟨i,hi⟩:=hm f
     exact ⟨b+i.val,by omega,by omega,hi⟩
 · rintro ⟨ha,hm⟩
   constructor
   · intro i ip h
     apply ha (b+i.val) (by omega)
     refine ⟨by omega,by omega,?_⟩
     intro u v bu ui iv vn
     have val:=h ⟨u-b,by omega⟩ ⟨v-b,by omega⟩
      (show u-b< i.val by omega) (show i.val≤ v-b by omega)
     simp only [Nat.add_sub_of_le bu,Nat.add_sub_of_le (show b≤ v by omega)] at val
     exact val
   · intro f
     obtain ⟨i,bi,inn,hi⟩:=hm f
     exact ⟨⟨i-b,by omega⟩,by simpa only [Nat.add_sub_of_le bi] using hi⟩
theorem Qpo {p:P (b+k+1)} :
 Qf7 p b l r flag↔Qhj p l r (Qcf flag):=by
 unfold Qf7
 rw [show b+k+1-(b+1)=k by omega]
 constructor
 · rintro ⟨⟨good,m,mx,⟨cut,atom⟩,cnt,mt⟩,maxi⟩
   have mb:=cut.1
   obtain ⟨z,bz,zn,hz⟩:=maxi.hit
   have Qb7:Qft p m b (l+k):=by
    intro i mi ib
    rcases mi.eq_or_lt with e|lt
    · subst i
      have diff:=inj p mx.1 zn
      have:=mx.2
      have:=bound p zn
      omega
    · rw [←hz]
      exact cut.2.2 i z lt ib bz zn
   refine ⟨good,⟨m,mb,mx,Qb7,cnt⟩,fun i ik=>maxi.all _ (by omega) (by omega),
    ⟨z-b,by omega,?_⟩,Qkm.mpr ⟨atom,mt⟩⟩
   rwa [Nat.add_sub_of_le bz]
 · rintro ⟨good,⟨m,mb,mx,Qb7,cnt⟩,sm,⟨a,ak,ha⟩,hw⟩
   have h:∀ i,b≤ i→ i< b+k+1→ Qb p i≤ l+k:=by
    intro i bi inn
    simpa only [Nat.add_sub_of_le bi] using sm (i-b) (by omega)
   have cut:Cut p (m+1) (b+k+1) b:=by
    refine ⟨mb,by omega,?_⟩
    exact fun i j mi ib bj jn=>lt_of_le_of_lt (h j bj jn) (Qb7 i (by omega) ib)
   obtain ⟨atom,mt⟩:=Qkm.mp hw
   exact ⟨⟨good,m,mx,⟨cut,atom⟩,cnt,mt⟩,h,b+a,by omega,by omega,ha⟩
theorem Qcp {α:Type} [Fintype α] (A:α→ Prop)
 (B:ℕ→ α→ Prop) (n:ℕ) (split:∀ x,A x↔∃ i,i< n∧B i x)
 (unique:∀ x i j,B i x→ B j x→ i=j) :
 Nat.card {x // A x} =∑i∈Finset.range n,Nat.card {x // B i x}:=by
 classical
 have count:∀ P:α→ Prop,Nat.card {x // P x} =∑x,if P x then (1:ℕ) else 0:=by
  intro P
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
 simp only [count]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro x _
 by_cases h:A x
 · obtain ⟨i,hi,u⟩:=(split x).mp h
   rw [if_pos h,Finset.sum_eq_single i,if_pos u]
   · intro j _ ne
     exact if_neg (fun bj=>ne (unique x j i bj u))
   · exact fun bad=>False.elim (bad (Finset.mem_range.mpr hi))
 · rw [if_neg h]
   symm
   exact Finset.sum_eq_zero fun i hi=>if_neg (fun bi =>
    h ((split x).mpr ⟨i,Finset.mem_range.mp hi,bi⟩))
noncomputable def Qbq (b l r:ℕ):=Nat.card {x:P (b+1) // K x l r}
noncomputable def Qds (l k:ℕ) (flag:Bool) :=
 Nat.card {y:P (l+k+1) // T y (Qcf flag)}
noncomputable def Qd5 (n r:ℕ) (flag:Bool):=Nat.card {p:P n // Class p r flag}
lemma Qnu (lb:l< b) (bn:b< n) :
 Nat.card {p:P n // Qf7 p b l r flag} =
  Qbq b l r*Qds l (n-(b+1)) flag:=by
 let k:=n-(b+1)
 have eq:n=b+k+1:=by unfold k; omega
 change _=_*Qds l k flag
 conv_lhs=>rw [eq]
 have e:(fun p:P (b+k+1)=>Qf7 p b l r flag) =
  (fun p=>Qhj p l r (Qcf flag)):=funext fun _=>propext Qpo
 rw [e]
 exact Qnl lb r k (Qcf flag)
theorem Qlw (n r:ℕ) (flag:Bool) :
 Qd5 n (r+1) flag =
  ∑ b∈Finset.range n,∑ l∈Finset.range b,
    Qbq b l r*Qds l (n-(b+1)) flag:=by
 unfold Qd5
 rw [Qcp _ (fun b p=>Qjd p b r flag) n (fun _=>Qmq)
  (fun _ _ _=>Qjd.unique)]
 refine Finset.sum_congr rfl fun b hb=>?_
 rw [Qcp _ (fun l p=>Qf7 p b l r flag) b (fun _=>Qmp)
  (fun _ _ _=>Qf7.unique)]
 exact Finset.sum_congr rfl fun l hl=>Qnu (Finset.mem_range.mp hl) (Finset.mem_range.mp hb)
end LastCode
namespace LastCode
open SkewGluing
variable {n a v i:ℕ} {p:P n} {q:P (n+1)}
def up (t i:ℕ):=if i< t then i else i+1
def down (t i:ℕ):=if i< t then i else i-1
lemma Qci (t:ℕ):StrictMono (up t):=by
 intro i j ij
 unfold up; split<;> split<;> omega
lemma Qkn (a i:ℕ):up a i≠a:=by unfold up; split<;> omega
lemma Qe4 (a:ℕ) (hi:i< n):up a i< n+1:=by unfold up; split<;> omega
lemma Qdm (ha:a≤ n) (hi:i< n+1) (ne:i≠a):down a i< n:=by unfold down; split<;> omega
lemma up_down (ne:i≠a):up a (down a i)=i:=by
 unfold down up; split<;> (try split)<;> omega
lemma down_up (a i:ℕ):down a (up a i)=i:=by
 unfold down up; split<;> (try split)<;> omega
structure Ins (a v:ℕ) (p:P n) (q:P (n+1)):Prop where
 ab:a≤ n
 vb:v≤ n
 fresh:Qb q a=v
 old:∀ i,i< n→ Qb q (up a i)=up v (Qb p i)
theorem Qfy (aN:a≤ n) (vN:v≤ n) (p:P n):∃ q,Ins a v p q:=by
 let f (i:ℕ):=if i=a then v else up v (Qb p (down a i))
 have hb:∀ i,i< n+1→ f i< n+1:=by
  intro i hi
  unfold f; split
  · omega
  · rename_i ne; exact Qe4 _ (bound _ (Qdm aN hi ne))
 obtain ⟨q,hq⟩:=realize f hb (by
  intro i j hi hj eq
  unfold f at eq
  split at eq<;> split at eq
  · omega
  · exact False.elim (Qkn _ _ eq.symm)
  · exact False.elim (Qkn _ _ eq)
  · rename_i ni nj
    have h:=inj p (Qdm aN hi ni) (Qdm aN hj nj) ((Qci v).injective eq)
    exact (up_down ni).symm.trans ((congrArg (up a) h).trans (up_down nj)))
 refine ⟨q,aN,vN,by rw [hq _ (by omega)]; simp [f],?_⟩
 intro i hi
 rw [hq _ (Qe4 _ hi)]
 simp only [f,if_neg (Qkn _ _),down_up]
theorem Qiy (aN:a≤ n) (vN:v≤ n) (hit:Qb q a=v):∃ p,Ins a v p q:=by
 let f (i:ℕ):=down v (Qb q (up a i))
 have ne:∀ i,i< n→ Qb q (up a i)≠v :=
  fun i hi eq=>Qkn _ _ (inj q (Qe4 a hi) (by omega) (eq.trans hit.symm))
 have hb:∀ i,i< n→ f i< n:=fun i hi=>Qdm vN (bound q (Qe4 a hi)) (ne i hi)
 obtain ⟨p,hp⟩:=realize f hb (by
  intro i j hi hj eq
  apply (Qci a).injective
  apply inj q (Qe4 a hi) (Qe4 a hj)
  have h:=congrArg (up v) eq
  unfold f at h
  rwa [up_down (ne i hi),up_down (ne j hj)] at h)
 refine ⟨p,aN,vN,hit,?_⟩
 intro i hi
 rw [hp _ hi]; exact (up_down (ne i hi)).symm
lemma Ins.unique (h:Ins a v p q) {q':P (n+1)} (h':Ins a v p q'):q=q':=by
 apply Qg6
 intro i hi
 by_cases e:i=a
 · subst i; exact h.fresh.trans h'.fresh.symm
 · have r:=(h.old _ (Qdm h.ab hi e)).trans (h'.old _ (Qdm h.ab hi e)).symm
   rwa [up_down e] at r
lemma Ins.Ql6 (h:Ins a v p q) {p':P n} (h':Ins a v p' q):p=p':=by
 apply Qg6
 intro i hi
 exact (Qci v).injective ((h.old i hi).symm.trans (h'.old i hi))
theorem Qem (aN:a≤ n) (vN:v≤ n)
 (A:P n→ Prop) (B:P (n+1)→ Prop) (hit:∀ q,B q→ Qb q a=v)
 (eq:∀ p q,Ins a v p q→ (A p↔B q)) :
 Nat.card {p // A p}=Nat.card {q // B q}:=by
 let f:{p // A p}→ {q // B q}:=fun p =>
  ⟨(Qfy aN vN p.val).choose,(eq _ _ (Qfy aN vN p.val).choose_spec).mp p.property⟩
 have spec:∀ p,Ins a v p.val (f p).val:=fun p=>(Qfy aN vN p.val).choose_spec
 refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
 · intro p p' e
   have h:=spec p'
   rw [←e] at h
   exact Subtype.ext ((spec p).Ql6 h)
 · intro q
   obtain ⟨p,hp⟩:=Qiy aN vN (hit _ q.property)
   let x:{p // A p}:=⟨p,(eq _ _ hp).mpr q.property⟩
   exact ⟨x,Subtype.ext ((spec x).unique hp)⟩
theorem Ins.select (h:Ins a v p q) :
 Valid p↔Clean (values q) (fun i=>i.val≠a):=by
 let e:Fin n→ Fin (n+1):=fun i=>⟨up a i.val,Qe4 a i.isLt⟩
 have mono:StrictMono e:=fun _ _ ij=>Qci a ij
 have sel:Selection q (fun i=>i.val≠a) p (OrderEmbedding.ofStrictMono e mono):=by
  constructor
  · intro i
    change i.val≠a↔∃ j,e j=i
    constructor
    · intro ne
      exact ⟨⟨down a i.val,Qdm h.ab i.isLt ne⟩,Fin.ext (up_down ne)⟩
    · rintro ⟨j,rfl⟩; exact Qkn _ _
  · intro i j
    have he:∀ i:Fin n,(q (e i)).val=up v (p i).val:=by
     intro r
     rw [←Qd,← Qd p]
     exact h.old r.val r.isLt
    change (p i).val< (p j).val↔(q (e i)).val< (q (e j)).val
    rw [he,he]; exact (Qci v).lt_iff_lt.symm
 exact sel.clean
lemma Ins.front (h:Ins 0 0 p q) (hi:i< n):Qb q (i+1)=Qb p i+1:=by
 simpa [up] using h.old i hi
lemma Ins.last (h:Ins n v p q) (hi:i< n):Qb q i=up v (Qb p i):=by
 have e:=h.old i hi
 rwa [show up n i=i by simp [up,hi]] at e
theorem Ins.Qh5 (h:Ins 0 0 p q):Valid p↔Valid q:=by
 rw [h.select]
 unfold Valid
 rw [Qde]
 refine ⟨?_,fun ok=>ok.restrict fun _ _=>trivial⟩
 intro c
 have hi:∀ a b,values q b< values q a→ a.val≠0:=by
  intro a b lt e
  have ha:values q a=0:=(Qd q a).symm.trans (e ▸ h.fresh)
  omega
 constructor
 · intro a b c' d ab bc cd ba ad dc _ _ _ _
   exact c.four a b c' d ab bc cd ba ad dc (hi a b ba) (by omega) (by omega) (by omega)
 · intro a b c' d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
   exact c.six a b c' d e f ab bc cd de ef bd df fa ac ce
    (hi a b (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega)
theorem Ins.Qgt (h:Ins n v p q) (hv:v≤ 1∨v=n):Valid p↔Valid q:=by
 rw [h.select]
 unfold Valid
 rw [Qde]
 refine ⟨?_,fun ok=>ok.restrict fun _ _=>trivial⟩
 intro c
 have Qz:∀ d,d.val=n→ values q d=v:=by
  intro d dn
  unfold values
  rw [←Qd,dn,h.fresh]
 have bd:∀ d,values q d< n+1:=fun d=>(q d).isLt
 constructor
 · intro a b c' d ab bc cd ba ad dc _ _ _ _
   have ne:d.val≠n:=by
    intro e
    have:=Qz d e
    have:=bd c'
    omega
   exact c.four a b c' d ab bc cd ba ad dc (by omega) (by omega) (by omega) ne
 · intro a b c' d e f ab bc cd de ef b1 df fa ac ce _ _ _ _ _ _
   have ne:f.val≠n:=by
    intro e'
    have:=Qz f e'
    have:=bd a
    omega
   exact c.six a b c' d e f ab bc cd de ef b1 df fa ac ce
    (by omega) (by omega) (by omega) (by omega) (by omega) ne
lemma Qea {α:Type} [Fintype α] (A B:α→ Prop) :
 Nat.card {x // A x}=Nat.card {x // A x∧B x}+Nat.card {x // A x∧¬ B x}:=by
 classical
 have count:∀ P:α→ Prop,Nat.card {x // P x} =∑x,if P x then (1:ℕ) else 0:=by
  intro P
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
 rw [count,count,count,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>?_
 by_cases b:B i<;> simp [b]
def Qhi (q:P n) (l k:ℕ):Prop :=
 Qkj q l∧(∃ a,a≤ k∧Qb q (l+a)=l+k) ∧
 Qcf false (Qd6 q l (k+1))∧Valid q
lemma Qpn {l k:ℕ} {w:P (l+k+1)} :
 T w (Qcf false)↔Qhi w l k :=
 ⟨fun ⟨⟨a,b⟩,c,d⟩=>⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩=>⟨⟨a,b⟩,c,d⟩⟩
lemma Qks (l k:ℕ):Qds l k false=Nat.card {w:P (l+k+1) // Qhi w l k} :=
 Nat.card_congr (Equiv.subtypeEquivRight (fun _=>Qpn))
lemma Ins.Qrq {l k:ℕ} (h:Ins 0 0 p q) (sz:n=l+k+1) :
 Qhi p l k↔Qhi q (l+1) k:=by
 have trans:∀ i,i≤ k→ Qb q (l+1+i)=Qb p (l+i)+1:=by
  intro i ik
  rw [show l+1+i=l+i+1 by omega,h.front (by omega)]
 have inc:Qkj p l↔Qkj q (l+1):=by
  constructor
  · intro c i j ij jl
    cases j with
    | zero=>omega
    | succ j =>
      rw [h.front (by omega)]
      cases i with
      | zero=>rw [h.fresh]; omega
      | succ i =>
        rw [h.front (by omega)]
        exact Nat.succ_lt_succ (c i j (by omega) (by omega))
  · intro c i j ij jl
    have e:=c (i+1) (j+1) (by omega) (by omega)
    rw [h.front (by omega),h.front (by omega)] at e
    omega
 have hit:(∃ a,a≤ k∧Qb p (l+a)=l+k) ↔
  ∃ a,a≤ k∧Qb q (l+1+a)=l+1+k:=by
  refine exists_congr fun i=>and_congr_right fun ik=>?_
  rw [trans i ik]; omega
 have win:Qcf false (Qd6 p l (k+1))↔Qcf false (Qd6 q (l+1) (k+1)):=by
  simp only [Qcf,Qd6,Bool.false_eq_true,false_implies,and_true]
  refine forall_congr' fun i=>imp_congr_right fun _=>not_congr ?_
  refine forall_congr' fun u=>forall_congr' fun v =>
   imp_congr_right fun _=>imp_congr_right fun _=>?_
  rw [trans v.val (by omega),trans u.val (by omega)]; omega
 unfold Qhi
 rw [inc,hit,win,h.Qh5]
lemma Qrb {l k:ℕ} {p:P (l+1+k+1)} :
 T p (Qcf true)↔Qhi p (l+1) k∧Qb p 0≠0:=by
 constructor
 · rintro ⟨v,⟨atom,zero⟩,valid⟩
   obtain ⟨i,hi⟩:=zero rfl
   refine ⟨⟨v.ord,v.hit,⟨atom,by simp⟩,valid⟩,?_⟩
   intro e
   have:=inj p (show l+1+i.val< l+1+k+1 by omega)
    (show 0< l+1+k+1 by omega) (hi.trans e.symm)
   omega
 · rintro ⟨⟨ord,hit,⟨atom,_⟩,valid⟩,ne⟩
   refine ⟨⟨ord,hit⟩,⟨atom,?_⟩,valid⟩
   intro _
   obtain ⟨i,inn,hi⟩:=Qew p (show 0< l+1+k+1 by omega)
   have pos:0< i:=Nat.pos_of_ne_zero (by intro e; subst i; contradiction)
   have big:l+1≤ i:=by
    by_contra v
    have:=ord 0 i pos (by omega)
    omega
   exact ⟨⟨i-(l+1),by omega⟩,by simpa only [Qd6,Nat.add_sub_of_le big] using hi⟩
theorem Qra (k:ℕ):Qds 0 k false=Qds 0 k true:=by
 refine Nat.card_congr (Equiv.subtypeEquivRight (fun p=>?_))
 constructor
 · rintro ⟨v,⟨atom,_⟩,valid⟩
   obtain ⟨i,inn,hi⟩:=Qew p (show 0< 0+k+1 by omega)
   exact ⟨v,⟨atom,fun _=>⟨⟨i,by omega⟩,by simpa only [Qd6,zero_add] using hi⟩⟩,valid⟩
 · exact fun ⟨v,⟨atom,_⟩,valid⟩=>⟨v,⟨atom,by simp⟩,valid⟩
theorem Qmo (l k:ℕ) :
 Qds (l+1) k false=Qds (l+1) k true+Qds l k false:=by
 have keep:Qds (l+1) k true =
  Nat.card {p:P (l+1+k+1) // Qhi p (l+1) k∧Qb p 0≠0} :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun _=>Qrb))
 rw [Qks,keep,Qks, Qea (fun p:P (l+1+k+1)=>Qhi p (l+1) k)
     (fun p=>Qb p 0=0),add_comm]
 apply congrArg (fun a=>_+a)
 rw [show l+1+k+1=l+k+1+1 by omega]
 symm
 apply Qem (Nat.zero_le _) (Nat.zero_le _) _ _ (fun _ h=>h.2)
 intro p q h
 exact (h.Qrq rfl).trans (and_iff_left h.fresh).symm
end LastCode
namespace LastCode
open SkewGluing
variable {n b l r:ℕ} {p:P n} {q:P (n+1)}
noncomputable def Qeo (n:ℕ):=Nat.card {p:P n // Valid p}
lemma Qd0 {m:ℕ} (h:m< b) :
 (slots p (m+1) b).card=0↔m+1=b:=by
 rw [Finset.card_eq_zero]
 constructor
 · intro e
   by_contra ne
   have a:m+1∈slots p (m+1) b :=
    Qm.mpr ⟨le_rfl,by omega,fun i _ i1 i2 _ _=>by omega⟩
   simp [e] at a
 · intro e
   apply Finset.eq_empty_of_forall_notMem
   intro i hi
   obtain ⟨_,_,_⟩:=Qm.mp hi
   omega
lemma Qr2 {x:P (b+1)} (h:K x l r):l< b:=by
 obtain ⟨_,⟨m,mb,peak,above,_⟩,_⟩:=h
 have:=above m le_rfl mb
 unfold Qbz at peak
 omega
lemma Qkc (h:b≤ l):Qbq b l r=0:=by
 have:IsEmpty {x:P (b+1) // K x l r}:=⟨fun x=>(Nat.not_lt.mpr h) (Qr2 x.property)⟩
 unfold Qbq; simp
lemma Ins.Qj8 (h:Ins n 0 p q) (a:ℕ):slots q a n=slots p a n:=by
 ext i
 rw [Qm,Qm]
 unfold Cut
 refine and_congr_right fun _=>and_congr_right fun upper =>
  forall_congr' fun u=>forall_congr' fun w=>imp_congr_right fun _ =>
  imp_congr_right fun ui=>imp_congr_right fun _=>imp_congr_right fun wn=>?_
 rw [h.last wn,h.last (by omega)]
 exact (Qci 0).lt_iff_lt
theorem Qnb (n r:ℕ):Qbq n 0 r=Qd5 n r false:=by
 symm
 apply Qem le_rfl (Nat.zero_le _) _ _ (fun _ h=>h.1.Qz)
 intro p q h
 have raised:∀ i,i< n→ Qb q i=Qb p i+1:=fun i hi=>by
  rw [h.last hi]; simp [up]
 have left:Left q 0:=by
  refine ⟨h.fresh,fun i j _ jb _ low=>?_⟩
  rw [raised j jb] at low
  omega
 have v:=h.Qgt (Or.inl (by omega))
 constructor
 · rintro ⟨valid,m,⟨mn,peak⟩,size,_⟩
   refine ⟨left,⟨m,mn,⟨by omega,?_⟩,?_,?_⟩,v.mp valid⟩
   · rw [raised m mn,peak]
   · intro i _ ibn; rw [raised i ibn]; omega
   · rw [h.Qj8,size]
 · rintro ⟨_,⟨m,mn,⟨_,peak⟩,_,size⟩,valid⟩
   rw [raised m mn] at peak
   rw [h.Qj8] at size
   exact ⟨v.mpr valid,m,⟨mn,by omega⟩,size,by simp [Qdz]⟩
theorem Qnk (n:ℕ):Qd5 (n+1) 0 false=Qeo n:=by
 symm
 apply Qem le_rfl le_rfl
 · rintro q ⟨_,m,⟨mb,p⟩,size,_⟩
   have:=(Qd0 mb).mp size
   have:m=n:=by omega
   subst m
   omega
 intro p q h
 have v:=h.Qgt (Or.inr rfl)
 exact ⟨fun a=>⟨v.mp a,n,⟨by omega,by rw [h.fresh]⟩,
  (Qd0 (by omega)).mpr rfl,by simp [Qdz]⟩,fun a=>v.mpr a.1⟩
theorem Qrs (n:ℕ):Qbq (n+1+1) 1 0=Qeo (n+1):=by
 rw [←Qnk]
 symm
 apply Qem le_rfl (show 1≤ n+1+1 by omega) _ _ (fun _ h=>h.1.Qz)
 intro p q h
 have v:=h.Qgt (Or.inl le_rfl)
 have peak:∀ m,m< n+1+1→ (Qbz p m↔Qbz q m):=by
  intro m mb
  unfold Qbz
  rw [h.last mb]
  unfold up
  split<;> omega
 constructor
 · rintro ⟨valid,m,pk,size,_⟩
   have mb:=pk.1
   have e:=(Qd0 mb).mp size
   have pk':=(peak m mb).mp pk
   refine ⟨⟨h.fresh,?_⟩,⟨m,mb,pk',?_,(Qd0 mb).mpr e⟩,v.mp valid⟩
   · intro i j ij jb il jl
     have a:=inj q (show i< n+1+1+1 by omega) (show j< n+1+1+1 by omega)
     have u:=inj q (show i< n+1+1+1 by omega) (show n+1+1< n+1+1+1 by omega)
     have w:=inj q (show j< n+1+1+1 by omega) (show n+1+1< n+1+1+1 by omega)
     have t:=h.fresh
     omega
   · intro i mi ib
     have:i=m:=by omega
     subst i; unfold Qbz at pk'; omega
 · rintro ⟨_,⟨m,mb,pk,_,size⟩,valid⟩
   exact ⟨v.mpr valid,m,(peak m mb).mpr pk,
    (Qd0 mb).mpr ((Qd0 mb).mp size),by simp [Qdz]⟩
lemma Qh7 {m:ℕ} (p:P (n+1)) :
 (slots p (m+1) (n+1)).card≤ n:=by
 have ss:slots p (m+1) (n+1)⊆(Finset.range (n+1)).erase 0:=by
  intro i hi
  obtain ⟨mi,ib,_⟩:=Qm.mp hi
  exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr ib⟩
 simpa [Finset.card_erase_of_mem] using Finset.card_le_card ss
theorem Qnq {N:ℕ} (hn:n≤ N) :
 Qeo (n+1) =∑j∈Finset.range (N+1),Qd5 (n+1) j false:=by
 apply Qcp Valid (fun j p=>Class p j false)
 · intro p
   constructor
   · intro v
     obtain ⟨m,mn,eq⟩:=Qew p (show n< n+1 by omega)
     exact ⟨_,Nat.lt_succ_of_le ((Qh7 (m:=m) p).trans hn),v,m,
      ⟨mn,by omega⟩,rfl,by simp [Qdz]⟩
   · rintro ⟨_,_,h⟩; exact h.1
 · rintro p i j ⟨_,m,⟨mb,h⟩,a,_⟩ ⟨_,l,⟨lb,g⟩,b,_⟩
   have:=inj p mb lb (by omega)
   subst l; omega
theorem Qmg:Qeo 0=1:=by
 have u:Subsingleton (P 0):=⟨fun p q=>Qg6 (fun i hi=>by omega)⟩
 have v:Valid (Equiv.refl (Fin 0)):=by
  rw [Valid,Qde]
  constructor<;> intro a<;> exact Fin.elim0 a
 have w:Nonempty {p:P 0 // Valid p}:=⟨_,v⟩
 unfold Qeo
 exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,w⟩
end LastCode
noncomputable section
namespace LastCode
open SkewRecurrences PowerSeries
def KS (j l:ℕ):S:=mk fun i=>(Qbq (l+1+i) l j:ℤ)
def CS (flag:Bool) (j:ℕ):S:=mk fun i=>(Qd5 (i+1) j flag:ℤ)
def BS:ℕ→ S
 | 0=>1
 | j+1=>CS true (j+1)
def TS (flag:Bool) (l:ℕ):S :=
 mk fun i=>if l< i then (Qds l (i-(l+1)) flag:ℤ) else 0
def FS:S:=mk fun i=>(Qeo i:ℤ)
def HS:S:=mk fun i=>(Qeo (i+1):ℤ)
lemma Qli (flag:Bool) (l:ℕ):coeff 0 (TS flag l)=0:=by
 simp [TS]
lemma Qfz (j:ℕ):KS j 0=CS false j:=by
 ext i
 simp only [KS,CS,coeff_mk,Qnb,zero_add,add_comm 1 i]
lemma Qgf {w f:ℕ→ S} {b:S}
 (h : ∀ N i:ℕ,i≤ N→ coeff i b =
    ∑ l∈Finset.range (N+1),coeff i (w l*f l)):Step w f b:=by
 intro N
 have d:X^(N+1)∣b -∑l∈Finset.range (N+1),w l*f l:=by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub,map_sum,h N i (by omega),sub_self]
 obtain ⟨e,eq⟩:=d
 exact ⟨e,sub_eq_iff_eq_add'.mp eq⟩
lemma Qnx (j l i:ℕ) (flag:Bool) :
 coeff i (TS flag l*KS j l) =
  ∑ b∈Finset.range (i+1),(Qbq b l j:ℤ)*Qds l (i-b) flag:=by
 rw [mul_comm,coeff_mul,
     Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b=>coeff a (KS j l)*coeff b (TS flag l))]
 simp only [KS,TS,coeff_mk]
 by_cases hi:i≤ l
 · rw [Finset.sum_eq_zero (s:=Finset.range (i+1)),Finset.sum_eq_zero]
   · intro b hb
     rw [Qkc (show b≤ l by have:=Finset.mem_range.mp hb; omega)]
     simp
   · intro a _
     rw [if_neg (by omega),mul_zero]
 let G:=fun b=>(Qbq b l j:ℤ)*Qds l (i-b) flag
 have split:=Finset.sum_range_add G (l+1) (i-l)
 have init:∑ b∈Finset.range (l+1),G b=0:=by
  refine Finset.sum_eq_zero fun b hb=>?_
  unfold G
  rw [Qkc (show b≤ l by have:=Finset.mem_range.mp hb; omega)]
  simp
 rw [show l+1+(i-l)=i+1 by omega,init,zero_add] at split
 refine Eq.trans ?_ split.symm
 have sub:Finset.range (i-l)⊆Finset.range (i+1):=Finset.range_mono (by omega)
 rw [←Finset.sum_subset sub]
 · refine Finset.sum_congr rfl fun a ha=>?_
   have:=Finset.mem_range.mp ha
   unfold G
   rw [if_pos (by omega),show i-a-(l+1)=i-(l+1+a) by omega]
 · intro a _ ha
   simp only [Finset.mem_range,not_lt] at ha
   rw [if_neg (by omega),mul_zero]
theorem Qmc (j:ℕ) (flag:Bool) :
 Step (TS flag) (KS j) (CS flag (j+1)):=by
 apply Qgf
 intro N i hi
 simp only [CS,coeff_mk,Qlw,Nat.cast_sum,Nat.cast_mul,Qnx]
 rw [Finset.sum_comm (s:=Finset.range (N+1))]
 refine Finset.sum_congr rfl fun b hb=>?_
 have:=Finset.mem_range.mp hb
 simp only [show i+1-(b+1)=i-b by omega]
 apply Finset.sum_subset (Finset.range_mono (by omega))
 intro l _ hl
 simp only [Finset.mem_range,not_lt] at hl
 rw [Qkc hl]; simp
theorem Qpt (j:ℕ):Step (TS false) (KS j) (KS (j+1) 0):=by
 rw [Qfz]; exact Qmc j false
theorem Qoq:Step (fun _=>1) (fun j=>KS j 0) HS:=by
 apply Qgf
 intro N i hi
 simp only [HS,one_mul,Qfz,CS,coeff_mk,Qnq hi,Nat.cast_sum]
lemma shift_zero (p:S):coeff 0 (X*p)=0:=by
 simp
lemma Qgm (p:S) (i:ℕ):coeff (i+1) (X*p)=coeff i p:=by
 simp
theorem Qh1:KS 0 0=FS∧KS 0 1=HS∧FS=1+X*HS∧BS 0=1:=by
 refine ⟨?_,?_,?_,rfl⟩
 · rw [Qfz]
   ext i
   simp [CS,FS,Qnk]
 · ext i
   simp only [KS,HS,coeff_mk,show 1+1+i=i+1+1 by omega,Qrs]
 · ext i
   rw [map_add]
   cases i with
   | zero=>simp [FS,shift_zero,Qmg]
   | succ i=>rw [Qgm]; simp [FS,HS]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
lemma Qq1:TS false 0=TS true 0:=by
 ext i; simp only [TS,coeff_mk,Qra]
theorem Qpf (l:ℕ):TS false (l+1)-TS true (l+1)=X*TS false l:=by
 ext i
 rw [map_sub]
 cases i with
 | zero=>rw [Qli,Qli,shift_zero,sub_zero]
 | succ i =>
   rw [Qgm]
   simp only [TS,coeff_mk,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
   split
   · rw [Qmo,Nat.cast_add,add_sub_cancel_left]
   · rw [sub_zero]
lemma Qqs (j n:ℕ) :
 (∑ l∈Finset.range (n+1+1),TS false l*KS j l) -
 (∑ l∈Finset.range (n+1+1),TS true l*KS j l) =
  X*∑ i∈Finset.range (n+1),TS false i*KS j (i+1):=by
 rw [←Finset.sum_sub_distrib,Finset.sum_range_succ',Qq1,sub_self,add_zero,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [←sub_mul,Qpf,mul_assoc]
theorem Qns (j:ℕ):∃ d,Step (TS false) (fun i=>KS j (i+1)) d ∧
 BS (j+1)=KS (j+1) 0-X*d:=by
 have eq:∀ n:ℕ,∃ e:S,KS (j+1) 0-BS (j+1) =
  X*((∑ i∈Finset.range (n+1),TS false i*KS j (i+1))+X^(n+1)*e):=by
  intro n
  obtain ⟨a,ha⟩:=Qpt j (n+1)
  obtain ⟨b,hb⟩:=Qmc j true (n+1)
  refine ⟨a-b,?_⟩
  rw [ha,BS,hb,add_sub_add_comm,Qqs,← mul_sub,pow_succ]
  ring
 obtain ⟨a,e⟩:=eq 0
 refine ⟨(∑ i∈Finset.range (0+1),TS false i*KS j (i+1))+X^(0+1)*a,?_,?_⟩
 swap
 · rw [←e,sub_sub_cancel]
 intro n
 obtain ⟨d,hd⟩:=eq n
 refine ⟨d,?_⟩
 apply PowerSeries.ext
 intro i
 have c:=congrArg (coeff (i+1)) (e.symm.trans hd)
 rwa [Qgm,Qgm] at c
def Qii:Prop:=∃ L:ℕ→ S,(∀ i,coeff 0 (L i)=0) ∧
 ∀ j l,Step L (fun t=>KS (j+t) l) (KS j (l+1)-KS j l)
theorem Qm2 (first:Qii) :
 ∃ Y Z:S,HS*Y=HS-FS∧FS*Z=HS ∧
   (∀ j l,KS j l=FS*Y^j*Z^l)∧(∀ j,BS j=Y^j):=by
 obtain ⟨L,hl,h⟩:=first
 exact factorization KS (TS false) L BS FS HS (Qli false) hl Qpt h Qoq Qh1 Qns
end LastCode
end
namespace LastCode
open PowerSeries
open OMA.S_oeis_a022558 (AvoidsPattern)
open SkewSlots (top bot J IsCut)
variable {n j:ℕ} {p:P (n+1)}
lemma Qh2 (p:P (n+1)):Qbz p (top p).val:=by
 refine ⟨(top p).isLt,?_⟩
 simp [Qd,top]
lemma Qhv {m:ℕ} (h:Qbz p m):m=(top p).val :=
 inj p h.1 (top p).isLt (Nat.succ.inj (h.2.trans (Qh2 p).2.symm))
lemma Qpv (p:P (n+1)) (i:Fin (n+1)) :
 IsCut p i↔Cut p ((top p).val+1) (n+1) i.val:=by
 constructor
 · rintro ⟨lt,e⟩
   refine ⟨lt,i.isLt,fun u v tu ui iv vb=>?_⟩
   have h:=e ⟨u,by omega⟩ ⟨v,vb⟩ tu ui iv
   simpa only [Qb,dif_pos vb,dif_pos (show u< n+1 by omega),Fin.lt_def] using h
 · rintro ⟨lt,_,e⟩
   refine ⟨lt,fun u v tu ui iv=>?_⟩
   have h:=e u.val v.val tu ui iv v.isLt
   rwa [Qd,Qd,← Fin.lt_def] at h
theorem Qej (p:P (n+1)):(slots p ((top p).val+1) (n+1)).card=J p:=by
 let e:SkewSlots.Cut p ≃ ↥(slots p ((top p).val+1) (n+1)):={
  toFun:=fun i=>⟨i.val.val,Qm.mpr ((Qpv _ _).mp i.property)⟩
  invFun:=fun i=>⟨⟨i.val,(Qm.mp i.property).2.1⟩,
   (Qpv _ _).mpr (Qm.mp i.property)⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl }
 unfold J
 rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
lemma Qeb:Class p j false↔Valid p∧J p=j:=by
 constructor
 · rintro ⟨v,m,h,c,_⟩
   rw [Qhv h,Qej] at c
   exact ⟨v,c⟩
 · exact fun ⟨v,c⟩=>⟨v,_,Qh2 p,(Qej p).trans c,by simp [Qdz]⟩
lemma Qo2:Class p j true↔Valid p∧J p=j∧top p< bot p:=by
 have zero:Qb p (bot p).val=0:=by simp [Qd,bot]
 constructor
 · rintro ⟨v,m,h,c,z⟩
   obtain ⟨i,mi,ib,e⟩:=z rfl
   rw [Qhv h,Qej] at c
   rw [Qhv h,inj p ib (bot p).isLt (e.trans zero.symm)] at mi
   exact ⟨v,c,mi⟩
 · exact fun ⟨v,c,e⟩=>⟨v,_,Qh2 p,(Qej p).trans c,fun _ =>
    ⟨_,e,(bot p).isLt,zero⟩⟩
lemma Qql (p:P (n+1)) (h:J p=0) (t:top p≤ bot p):n=0:=by
 have c:=(Qej p).trans h
 have e:=(Qd0 (top p).isLt).mp c
 exact (SkewSlots.Qer p).mp (Fin.ext (by omega))
lemma Qqy (j:ℕ):BS j=mk fun n =>
 (Nat.card {p:P (n+1) // Valid p∧J p=j∧top p≤ bot p}:ℤ):=by
 ext n
 rw [coeff_mk]
 cases j with
 | succ j =>
   rw [BS,CS,coeff_mk]
   congr 1
   apply Nat.card_congr
   refine Equiv.subtypeEquivRight fun p=>?_
   rw [Qo2]
   refine and_congr_right fun _=>and_congr_right fun hj =>
    ⟨le_of_lt,fun le=>lt_of_le_of_ne le ?_⟩
   intro e
   have:=SkewSlots.Qf9 p e
   omega
 | zero =>
   rw [BS,coeff_one]
   by_cases h:n=0
   · subst n
     rw [if_pos rfl]
     have c:Qd5 (0+1) 0 false =
      Nat.card {p:P (0+1) // Valid p∧J p=0∧top p≤ bot p}:=by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun p=>?_)
      rw [Qeb,and_iff_left (((SkewSlots.Qer p).mpr rfl).le)]
     rw [←c,Qnk,Qmg,Nat.cast_one]
   · rw [if_neg h]
     have:IsEmpty {p:P (n+1) // Valid p∧J p=0∧top p≤ bot p} :=
      ⟨fun p=>h (Qql _ p.property.2.1 p.property.2.2)⟩
     rw [Nat.card_of_isEmpty,Nat.cast_zero]
def Qnp:Prop :=
 let C₀:=fun (n:ℕ) (p:Equiv.Perm (Fin n)) =>
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]
 let J:=fun (n:ℕ) (p:Equiv.Perm (Fin (n+1))) =>
  Nat.card {i:Fin (n+1) // p.symm (Fin.last n)< i ∧
   ∀ u v,p.symm (Fin.last n)< u→ u< i→ i≤ v→ p v< p u}
 let A:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j}:ℤ)
 let B:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j ∧
    p.symm (Fin.last n)≤ p.symm 0}:ℤ)
 ∀ h : ℕ→ ℤ,(∀ n,h n=(Nat.card {p:Equiv.Perm (Fin n) // C₀ n p}:ℤ)) →
   let F:=mk h
   let H:=mk (fun n=>h (n+1))
   ∃ Y:PowerSeries ℤ,H*Y=H-F ∧
     (∀ j,A j=F*Y^j)∧(∀ j,B j=Y^j)
theorem Qr0 (first:Qii):Qnp:=by
 obtain ⟨Y,Z,hy,_,k,b⟩:=Qm2 first
 intro h eq
 have he:h=fun n=>(Qeo n:ℤ):=funext eq
 subst h
 refine ⟨Y,hy,?_,?_⟩
 · intro j
   have a:=k j 0
   rw [Qfz,pow_zero,mul_one] at a
   refine Eq.trans ?_ a
   ext n
   rw [CS,coeff_mk,coeff_mk]
   congr 1
   exact Nat.card_congr (Equiv.subtypeEquivRight fun _=>Qeb.symm)
 · intro j
   exact (Qqy j).symm.trans (b j)
end LastCode
namespace LastCode
variable {n b a i l r j d:ℕ}
lemma Ins.Qkq {p:P (b+1)} {q:P (b+1+1)} (h:Ins 0 0 p q) (m:ℕ) :
 (slots p (m+1) b).card=(slots q (m+1+1) (b+1)).card:=by
 have iff:∀ i,i∈slots p (m+1) b↔i+1∈slots q (m+1+1) (b+1):=by
  intro i
  rw [Qm,Qm]
  constructor
  · rintro ⟨mi,ib,s⟩
    refine ⟨by omega,by omega,?_⟩
    intro u v um ui iv vb
    cases u with
    | zero=>omega
    | succ u =>
      cases v with
      | zero=>omega
      | succ v =>
        rw [h.front (by omega),h.front (by omega)]
        exact Nat.succ_lt_succ (s u v (by omega) (by omega) (by omega) (by omega))
  · rintro ⟨mi,ib,s⟩
    refine ⟨by omega,by omega,?_⟩
    intro u v mu ui iv vb
    have e:=s (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
    rw [h.front (by omega),h.front (by omega)] at e
    omega
 refine Finset.card_bij (fun i _=>i+1) (fun i hi=>(iff i).mp hi)
  (fun i _ j _ eq=>by omega) ?_
 intro i hi
 cases i with
 | zero=>have:=(Qm.mp hi).1; omega
 | succ i=>exact ⟨i,(iff i).mpr hi,rfl⟩
lemma Ins.Qq6 {p:P (b+1)} {q:P (b+1+1)} (h:Ins 0 0 p q) :
 K p l j↔K q (l+1) j:=by
 have ord:Left p l↔Left q (l+1):=by
  constructor
  · rintro ⟨Qz,inc⟩
    refine ⟨by rw [h.front (by omega),Qz],?_⟩
    intro u v uv vb ul vl
    cases v with
    | zero=>omega
    | succ v =>
      rw [h.front (by omega)] at vl ⊢
      cases u with
      | zero=>rw [h.fresh]; omega
      | succ u =>
        rw [h.front (by omega)] at ul ⊢
        exact Nat.succ_lt_succ (inc u v (by omega) (by omega) (by omega) (by omega))
  · rintro ⟨Qz,inc⟩
    rw [h.front (by omega)] at Qz
    refine ⟨by omega,?_⟩
    intro u v uv vb ul vl
    have e:=inc (u+1) (v+1) (by omega) (by omega)
     (by rw [h.front (by omega)]; omega) (by rw [h.front (by omega)]; omega)
    rw [h.front (by omega),h.front (by omega)] at e
    omega
 unfold K
 rw [ord,h.Qh5]
 refine and_congr_right fun _=>and_congr_left fun _=>?_
 constructor
 · rintro ⟨m,mb,⟨_,peak⟩,above,size⟩
   refine ⟨m+1,by omega,⟨by omega,by rw [h.front (by omega),peak]⟩,?_,(h.Qkq m).symm.trans size⟩
   intro i mi ib
   cases i with
   | zero=>omega
   | succ i =>
     rw [h.front (by omega)]
     exact Nat.succ_lt_succ (above i (by omega) (by omega))
 · rintro ⟨m,mb,⟨_,peak⟩,above,size⟩
   cases m with
   | zero=>rw [h.fresh] at peak; omega
   | succ m =>
     rw [h.front (by omega)] at peak
     refine ⟨m,by omega,⟨by omega,by omega⟩,?_,(h.Qkq m).trans size⟩
     intro i mi ib
     have e:=above (i+1) (by omega) (by omega)
     rw [h.front (by omega)] at e
     omega
theorem Qms (b l j:ℕ) :
 Nat.card {q:P (b+1+1) // K q (l+1) j∧Qb q 0=0}=Qbq b l j:=by
 symm
 apply Qem (Nat.zero_le _) (Nat.zero_le _) _ _ (fun _ h=>h.2)
 intro p q h
 exact h.Qq6.trans (and_iff_left h.fresh).symm
def Qhc (p:P (b+1)) (l j d:ℕ):Prop :=
 K p (l+1) j∧∃ s,0< s∧s< b∧Qb p s=0 ∧
   ∃ a,a< s∧Qb p a+d=b∧∀ i,i< s→ Qb p a≤ Qb p i
lemma Qhc.unique {p:P (b+1)} {e:ℕ} (h:Qhc p l j d) (g:Qhc p l j e):d=e:=by
 obtain ⟨_,s,_,sb,z,a,as',ha,ma⟩:=h
 obtain ⟨_,t,_,tb,w,c,ct,hc,mc⟩:=g
 have eq:=inj p (show s< b+1 by omega) (show t< b+1 by omega) (z.trans w.symm)
 subst t
 have:=ma c ct
 have:=mc a as'
 omega
lemma Qqv {p:P (b+1)} (sz:b=l+1+i+1) :
 K p (l+1) j∧Qb p 0≠0↔∃ d,d< i+1∧Qhc p l j d:=by
 constructor
 · rintro ⟨h,ne⟩
   obtain ⟨s,sb,z⟩:=Qew p (show 0< b+1 by omega)
   have Qz:=h.1.Qz
   have pos:0< s:=Nat.pos_of_ne_zero (fun e=>ne (e ▸ z))
   have lt:s< b:=by
    by_contra u
    have eq:s=b:=by omega
    subst s
    omega
   obtain ⟨a,ha,m⟩:=Finset.exists_min_image (Finset.range s) (Qb p)
    ⟨0,Finset.mem_range.mpr pos⟩
   have asi:=Finset.mem_range.mp ha
   have big:l+1< Qb p a:=by
    by_contra! low
    have:=h.1.ord a s asi lt low (by omega)
    omega
   have bd:=bound p (show a< b+1 by omega)
   exact ⟨b-Qb p a,by omega,h,s,pos,lt,z,a,asi,by omega,
    fun r hr=>m r (Finset.mem_range.mpr hr)⟩
 · rintro ⟨_,_,h,s,pos,sb,z,_⟩
   exact ⟨h,fun u=>(Nat.ne_of_gt pos) (inj p (by omega) (by omega) (z.trans u.symm))⟩
lemma Qhc.pos {p:P (b+1)} (h:Qhc p l j d):0< d:=by
 obtain ⟨k,s,_,sb,z,a,asi,ha,_⟩:=h
 obtain ⟨m,_,⟨mb,peak⟩,above,_⟩:=k.2.1
 have sm:s< m:=by
  by_contra! u
  have:=above s u sb
  omega
 have:=inj p (show a< b+1 by omega) mb
 omega
noncomputable def Qe8 (i l j d:ℕ) :=
 Nat.card {p:P (l+1+i+1+1) // Qhc p l j d}
lemma Qqu (i l j:ℕ):Qe8 i l j 0=0:=by
 have:IsEmpty {p:P (l+1+i+1+1) // Qhc p l j 0} :=
  ⟨fun p=>(Nat.lt_irrefl 0) p.property.pos⟩
 exact Nat.card_of_isEmpty
theorem Qk4 (i l j:ℕ) :
 Qbq (l+1+1+i) (l+1) j =
  Qbq (l+1+i) l j+∑ d∈Finset.range (i+1),Qe8 i l j d:=by
 rw [show l+1+1+i=l+1+i+1 by omega]
 unfold Qbq
 rw [Qea _ (fun p=>Qb p 0=0),Qms]
 apply congrArg (fun x=>Qbq (l+1+i) l j+x)
 exact Qcp _ (fun d p=>Qhc p l j d) _ (fun _=>Qqv rfl)
  (fun _ _ _=>Qhc.unique)
theorem Qpu {p:P (l+1+i+1)} (h:K p l j):j≤ i:=by
 obtain ⟨m,mb,⟨_,peak⟩,above,size⟩:=h.2.1
 have sub:(slots p (m+1) (l+1+i)).card≤ (Finset.range i).card:=by
  apply Finset.card_le_card_of_injOn (fun r=>Qb p r-(l+1))
  · intro r hr
    obtain ⟨mr,rb,_⟩:=Qm.mp hr
    have lt:=above r (by omega) rb
    have ne:=inj p (show r< l+1+i+1 by omega) (show m< l+1+i+1 by omega)
    have:=bound p (show r< l+1+i+1 by omega)
    change Qb p r-(l+1)∈Finset.range i
    rw [Finset.mem_range]; omega
  · intro r hr s hs e
    obtain ⟨mr,rb,_⟩:=Qm.mp hr
    obtain ⟨ms,sb,_⟩:=Qm.mp hs
    have:=above r (by omega) rb
    have:=above s (by omega) sb
    change Qb p r-(l+1)=Qb p s-(l+1) at e
    exact inj p (by omega) (by omega) (by omega)
 rwa [Finset.card_range,size] at sub
end LastCode
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
def Qqc {d:ℕ} (x:P (d+1)) (s:ℕ):Prop :=
 Valid x∧Qb x d=d∧(∃ i,i< s∧Qb x i=0) ∧
  ∀ i k,s≤ i→ i< k→ k≤ d→ Qb x i< Qb x k
def Qmx (d s:ℕ):=Nat.card {x:P (d+1) // Qqc x s}
def multiplicity (d s t:ℕ):ℕ :=
 if d=s then (if t=0 then 1 else 0) else (t+(d-s-1)).choose (d-s-1)
def weight (d t:ℕ):=∑ a∈Finset.range d,Qmx d (a+1)*multiplicity d (a+1) t
def LS (t:ℕ):S:=mk fun d=>(weight d t:ℤ)
def Qf8:Prop:=∀ i l j d:ℕ,0< d→ d≤ i →
 Qe8 i l j d =
  ∑ t∈Finset.range (i-d+1),weight d t*Qbq (l+1+(i-d)) l (j+t)
lemma Qky {l i j:ℕ} (h:i< j):Qbq (l+1+i) l j=0:=by
 have:IsEmpty {p:P (l+1+i+1) // K p l j} :=
  ⟨fun p=>Nat.not_le.mpr h (Qpu p.property)⟩
 exact Nat.card_of_isEmpty
lemma Qn4 (f:Qf8) (N i l j d:ℕ) (hi:i≤ N) (hd:d≤ i) :
 Qe8 i l j d =
  ∑ t∈Finset.range (N+1),weight d t*Qbq (l+1+(i-d)) l (j+t):=by
 by_cases hz:d=0
 · subst d; simp [weight,Qqu]
 rw [f _ _ _ _ (by omega) hd]
 apply Finset.sum_subset (Finset.range_mono (by omega))
 intro t _ ht
 simp only [Finset.mem_range,not_lt] at ht
 rw [Qky (show i-d< j+t by omega),mul_zero]
theorem Qhg (f:Qf8):Qii:=by
 refine ⟨LS,fun i=>by simp [LS,weight],?_⟩
 intro j l
 apply Qgf
 intro N i hi
 rw [map_sub]
 have mul:∀ t,coeff i (LS t*KS (j+t) l) =
  ∑ d∈Finset.range (i+1),
    (weight d t:ℤ)*Qbq (l+1+(i-d)) l (j+t):=by
  intro t
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
   (fun a b=>coeff a (LS t)*coeff b (KS (j+t) l))]
  simp only [LS,KS,coeff_mk]
 simp only [mul]
 simp only [KS,coeff_mk,Qk4,Nat.cast_add,add_sub_cancel_left,Nat.cast_sum]
 rw [Finset.sum_comm (s:=Finset.range (N+1))]
 refine Finset.sum_congr rfl fun d hd=>?_
 have:=Finset.mem_range.mp hd
 rw [Qn4 f N i l j d hi (by omega),Nat.cast_sum]
 simp only [Nat.cast_mul]
theorem Qno (f:Qf8):Qnp:=Qr0 (Qhg f)
end LastCode
end
namespace LastCode
variable {n a b i j:ℕ} {p:P n}
def Qdl (p:P n) (a b i:ℕ):=i=b∨Cut p a b i
lemma Qdl.bounds (h:Qdl p a b i) (ab:a≤ b):a≤ i∧i≤ b:=by
 rcases h with rfl|⟨_,_,_⟩<;> omega
lemma Qdl.across (h:Qdl p a b i) :
 ∀ u v,a≤ u→ u< i→ i≤ v→ v< b→ Qb p v< Qb p u:=by
 rcases h with rfl|⟨_,_,g⟩
 · intros; omega
 exact g
lemma Qdl.right (h:Qdl p a b i) (ij:i≤ j) :
 Cut p i b j↔Cut p a b j:=by
 rcases h with rfl|⟨ai,ib,g⟩
 · unfold Cut; constructor<;> rintro ⟨_,_,_⟩<;> omega
 constructor
 · rintro ⟨_,jb,c⟩
   refine ⟨by omega,jb,?_⟩
   intro u v au uj jv vb
   rcases lt_or_ge u i with ui|ui
   · exact g u v au ui (ij.trans jv) vb
   · exact c u v ui uj jv vb
 · rintro ⟨_,jb,c⟩
   exact ⟨ij,jb,fun u v iu uj jv vb=>c u v (ai.trans iu) uj jv vb⟩
lemma Qdl.sub (h:Qdl p a b i):slots p i b⊆slots p a b:=by
 intro r hr
 have k:=Qm.mp hr
 exact Qm.mpr ((h.right k.1).mp k)
lemma Qdl.strict (h:Qdl p a b i) (g:Qdl p a b j) (ij:i< j) :
 (slots p j b).card< (slots p i b).card:=by
 have ai:a≤ i∧i< b:=by
  rcases h with rfl|⟨_,_,_⟩
  · rcases g with rfl|⟨_,_,_⟩<;> omega
  omega
 apply Finset.card_lt_card
 constructor
 · intro r hr
   have k:=Qm.mp hr
   exact Qm.mpr ((h.right (ij.le.trans k.1)).mpr (Qm.mp (g.sub hr)))
 · intro sub
   have e:=sub (show i∈slots p i b from
    Qm.mpr ⟨le_rfl,ai.2,fun u _ _ _ _ _=>by omega⟩)
   have:=(Qm.mp e).1
   omega
lemma Qdl.unique (h:Qdl p a b i) (g:Qdl p a b j)
 (e:(slots p i b).card=(slots p j b).card):i=j:=by
 rcases lt_trichotomy i j with lt|lt|lt
 · have:=h.strict g lt; omega
 · exact lt
 · have:=g.strict h lt; omega
theorem Qiz (p:P n) (a b r:ℕ) (le:r≤ (slots p a b).card) :
 ∃! i,Qdl p a b i∧(slots p i b).card=r:=by
 let U:=insert b (slots p a b)
 have mem:∀ i,i∈U↔Qdl p a b i:=by
  intro i; simp only [U,Finset.mem_insert,Qm,Qdl]
 let f:=fun i=>(slots p i b).card
 have inj:Set.InjOn f U:=fun i hi j hj e =>
  ((mem i).mp hi).unique ((mem j).mp hj) e
 have sub:U.image f⊆Finset.range ((slots p a b).card+1):=by
  intro t ht
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ht
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card ((mem i).mp hi).sub))
 have out:b∉slots p a b:=fun h=>(Nat.lt_irrefl b) (Qm.mp h).2.1
 have same:U.image f=Finset.range ((slots p a b).card+1):=by
  apply Finset.eq_of_subset_of_card_le sub
  rw [Finset.card_image_of_injOn inj,Finset.card_range,Finset.card_insert_of_notMem out]
 obtain ⟨i,hi,e⟩:=Finset.mem_image.mp
  (show r∈U.image f by rw [same,Finset.mem_range]; omega)
 refine ⟨i,⟨(mem i).mp hi,e⟩,?_⟩
 exact fun j g=>g.1.unique ((mem i).mp hi) (g.2.trans e.symm)
end LastCode
namespace LastCode
open SkewGluing
variable {n i m:ℕ} {p:P n} {q:P (n+1)}
lemma Ins.Qcw (h:Ins i n p q) {r:ℕ} (rn:r< n) :
 Qb q (up i r)=Qb p r:=by
 exact (h.old r rn).trans (if_pos (bound p rn))
lemma Ins.Qbh (h:Ins i n p q) {r:ℕ} (ri:r< i) :
 Qb q r=Qb p r:=by
 simpa only [up,if_pos ri] using h.Qcw (ri.trans_le h.ab)
lemma Ins.Qbx (h:Ins i n p q) {r:ℕ} (ir:i≤ r) (rn:r< n) :
 Qb q (r+1)=Qb p r:=by
 simpa only [up,if_neg (not_lt.mpr ir)] using h.Qcw rn
theorem Ins.Qkb (h:Ins i n p q) (peak:Qbz p m)
 (cut:Qdl p (m+1) n i):Valid p↔Valid q:=by
 have ⟨mn,pm⟩:=peak
 have ⟨mi,inn⟩:=cut.bounds mn
 let M:Fin (n+1):=⟨m,by omega⟩
 have mv:values q M+1=n:=by
  change (q M).val+1=n
  rw [←Qd]
  exact (congrArg Nat.succ (h.Qbh (show m< i by omega))).trans pm
 have rep:∀ u v w:Fin (n+1),u< v→ v< w→ v.val=i →
  values q u< values q w→ u< M∧M< w∧values q w< values q M:=by
  intro u v w uv vw vi rise
  have ui:u.val< i:=by omega
  have iw:i≤ w.val-1:=by omega
  have wn:w.val-1< n:=by omega
  have eq:values q w=Qb p (w.val-1):=by
   rw [←h.Qbx iw wn,show w.val-1+1=w.val by omega,Qd]
  have lt:=bound p wn
  have small:values q w< values q M:=by
   have ne:=inj p wn mn
   omega
  refine ⟨?_,show m< w.val by omega,small⟩
  have eu:values q u=Qb p u.val:=(Qd q u).symm.trans (h.Qbh ui)
  change u.val< m
  by_contra! mu
  have strict:m< u.val:=by
   by_contra! le
   have e:u=M:=Fin.ext (show u.val=m by omega)
   rw [e] at rise; omega
  have:=cut.across _ _ strict ui iw wn
  omega
 rw [h.select]
 unfold Valid
 rw [Qde]
 refine ⟨?_,fun ok=>ok.restrict fun _ _=>trivial⟩
 intro old
 constructor
 · intro a b c d ab bc cd ba ad dc _ _ _ _
   by_cases e:c.val=i
   · obtain ⟨bm,md,dm⟩:=rep b c d bc cd e (ba.trans ad)
     exact old.four a b M d ab bm md ba ad dm (by omega) (by omega)
      (show m≠i by omega) (by omega)
   · have lt:values q c< n:=by
      have ne:=inj q c.isLt (show i< n+1 by omega)
      rw [Qd,h.fresh] at ne
      unfold values; omega
     have away:∀ z:Fin (n+1),values q z< n→ z.val≠i:=by
      intro z l eq
      have ce:values q z=n:=(Qd q z).symm.trans (eq ▸ h.fresh)
      omega
     exact old.four a b c d ab bc cd ba ad dc (away a (by omega))
      (away b (by omega)) e (away d (by omega))
 · intro a b c d e f ab bc cd de ef bd df fa ac ce _ _ _ _ _ _
   by_cases z:e.val=i
   · obtain ⟨dm,mf,fm⟩:=rep d e f de ef z df
     have lt:values q c< values q M:=by
      have eq:values q e=n:=(Qd q e).symm.trans (z ▸ h.fresh)
      have ne:=inj q c.isLt M.isLt
      rw [Qd,Qd] at ne
      have:c.val< M.val:=by omega
      unfold values at *
      omega
     exact old.six a b c d M f ab bc cd dm mf bd df fa ac lt (by omega) (by omega)
      (by omega) (by omega) (show m≠i by omega) (by omega)
   · have lt:values q e< n:=by
      have ne:=inj q e.isLt (show i< n+1 by omega)
      rw [Qd,h.fresh] at ne
      unfold values; omega
     have away:∀ w:Fin (n+1),values q w< n→ w.val≠i:=by
      intro w l eq
      have ce':values q w=n:=(Qd q w).symm.trans (eq ▸ h.fresh)
      omega
     exact old.six a b c d e f ab bc cd de ef bd df fa ac ce (away a (by omega))
      (away b (by omega)) (away c (by omega)) (away d (by omega)) z (away f (by omega))
lemma Ins.Qgr (h:Ins i n p q) :
 (slots q (i+1) (n+1)).card=(slots p i n).card:=by
 have iff:∀ t,t∈slots p i n↔t+1∈slots q (i+1) (n+1):=by
  intro t
  rw [Qm,Qm]
  constructor
  · rintro ⟨it,tn,s⟩
    refine ⟨by omega,by omega,?_⟩
    intro u v iu ut tv vn
    cases u with
    | zero=>omega
    | succ u =>
      cases v with
      | zero=>omega
      | succ v =>
        rw [h.Qbx (by omega) (by omega),h.Qbx (by omega) (by omega)]
        exact s u v (by omega) (by omega) (by omega) (by omega)
  · rintro ⟨it,tn,s⟩
    refine ⟨by omega,by omega,?_⟩
    intro u v iu ut tv vn
    have e:=s (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
    rwa [h.Qbx (by omega) (by omega),h.Qbx (by omega) (by omega)] at e
 symm
 refine Finset.card_bij (fun t _=>t+1) (fun t ht=>(iff t).mp ht)
  (fun t _ j _ eq=>by omega) ?_
 intro t ht
 cases t with
 | zero=>have:=(Qm.mp ht).1; omega
 | succ t=>exact ⟨t,(iff t).mpr ht,rfl⟩
theorem Qrt (pk:Qbz p m) (ok:Valid p)
 (r:ℕ) (hr:r≤ (slots p (m+1) n).card) :
 ∃! q:P (n+1),Valid q∧∃ i,Qdl p (m+1) n i∧Ins i n p q ∧
  Qbz q i∧(slots q (i+1) (n+1)).card=r:=by
 obtain ⟨a,⟨cut,e⟩,uniq⟩:=Qiz p _ _ r hr
 have an:=(cut.bounds pk.1).2
 obtain ⟨q,h⟩:=Qfy an le_rfl p
 refine ⟨q,⟨(h.Qkb pk cut).mp ok,a,cut,h,⟨by omega,by rw [h.fresh]⟩,
  h.Qgr.trans e⟩,?_⟩
 rintro w ⟨_,i,c,g,_,u⟩
 have:=uniq i ⟨c,g.Qgr.symm.trans u⟩
 subst i
 exact g.unique h
end LastCode
namespace LastCode
variable {n b B l j i m:ℕ} {p:P (b+1)} {q:P (b+1+1)}
def Qje (x:P n) (B:ℕ):Prop :=
 ∀ u v,u< v→ v< n→ B≤ Qb x u→ B≤ Qb x v→ Qb x u< Qb x v
def Qkl (x:P n) (B:ℕ):Prop :=
 ∀ u v w z,u< v→ v< w→ w< z→ z< n →
   B≤ Qb x u→ Qb x v< B→ B≤ Qb x w→ Qb x z< B→ Qb x z< Qb x v
def Qru (x:P (b+1)) (B l:ℕ):Prop :=
 ∀ u v,u≤ v→ v< b→ B≤ Qb x u→ l< Qb x v
structure Marked (x:P (b+1)) (B l:ℕ):Prop where
 left:Left x l
 good:Valid x
 asc:Qje x B
 gaps:Qkl x B
 early:Qru x B l
def Qdi (x:P (b+1)) (j:ℕ):Prop :=
 ∃ m,Qbz x m∧(slots x (m+1) (b+1)).card=j+1
def Chain (x:P (b+1)) (B l j:ℕ):Prop:=Marked x B l∧Qdi x j
lemma Qez (p:P (b+1)):∃ m,Qbz p m:=by
 obtain ⟨m,h,e⟩:=Qew p (show b< b+1 by omega)
 exact ⟨m,h,by omega⟩
lemma Qjw (Qz:Left p l) (lt:l< b) (pk:Qbz p m):m< b:=by
 have:=Qz.Qz
 unfold Qbz at pk
 by_contra h
 have eq:m=b:=by omega
 subst m; omega
lemma Qje.small (a:Qje p B) (pk:Qbz p m) (mb:B≤ b) {u:ℕ}
 (mu:m< u) (ub:u< b+1):Qb p u< B:=by
 by_contra! h
 have:=bound p ub
 have:=pk.2
 have:=a m u mu ub (by omega) h
 omega
lemma Qep (p:P (b+1)) {a:ℕ} (ab:a≤ b)
 (h:∀ r,a≤ r→ r< b→ Qb p b< Qb p r) :
 (slots p a (b+1)).card=(slots p a b).card+1:=by
 have cut:Cut p a (b+1) b:=by
  refine ⟨ab,by omega,?_⟩
  intro u v au ub bv vn
  have:v=b:=by omega
  subst v; exact h u au ub
 have eq:slots p a (b+1)=insert b (slots p a b):=by
  ext i
  rw [Qm,Finset.mem_insert,Qm]
  rcases lt_trichotomy i b with lt|eq|gt
  · rw [cut.Qdp lt,or_iff_right lt.ne]
  · subst i; exact iff_of_true cut (Or.inl rfl)
  · unfold Cut
    omega
 rw [eq,Finset.card_insert_of_notMem]
 exact fun hb=>(Nat.lt_irrefl _) (Qm.mp hb).2.1
lemma Marked.Qrv (u:Marked p B l) (lo:l< B) (hi:B≤ b) (r:Qdi p j) :
 K p l j:=by
 obtain ⟨m,pk,size⟩:=r
 have mb:=Qjw u.left (by omega) pk
 have high:Qft p m b l:=fun v mv vb=>u.early m v mv vb (by have:=pk.2; omega)
 have e:=Qep p (show m+1≤ b by omega)
  (fun v mv vb=>by rw [u.left.Qz]; exact high v (by omega) vb)
 exact ⟨u.left,⟨m,mb,pk,high,by omega⟩,u.good⟩
lemma K.Qke (h:K p l j):Qdi p j:=by
 obtain ⟨left,⟨m,mb,pk,high,r⟩,_⟩:=h
 refine ⟨m,pk,?_⟩
 rw [Qep p (show m+1≤ b by omega),r]
 intro u mu ub; rw [left.Qz]; exact high u (by omega) ub
lemma Qgp (lo:l< b):Chain p b l j↔K p l j:=by
 refine ⟨fun h=>h.1.Qrv lo le_rfl h.2,fun h=>⟨?_,K.Qke h⟩⟩
 obtain ⟨left,⟨m,_,pk,high,_⟩,v⟩:=h
 have one:∀ i,i< b+1→ b≤ Qb p i→ i=m:=by
  intro i ib hi
  have:=bound p ib
  exact inj p ib pk.1 (by have:=pk.2; omega)
 refine ⟨left,v,?_,?_,?_⟩
 · intro u w uw wb hu hw
   have:=one u (by omega) hu
   have:=one w wb hw
   omega
 · intro u v w z uv vw wz zn hu _ hw _
   have:=one u (by omega) hu
   have:=one w (by omega) hw
   omega
 · intro u v uv vb hu
   exact high v (by have:=one u (by omega) hu; omega) vb
lemma Ins.Qjy (h:Ins i (b+1) p q) (v:Valid q):Valid p:=by
 apply h.select.mpr
 rw [Valid,SkewGluing.Qde] at v
 exact v.restrict fun _ _=>trivial
lemma Ins.Qp4 (h:Ins i (b+1) p q) (lo:l< B) (hi:B≤ b)
 (g:Marked q B l):Marked p B l∧∀ m,Qbz p m→ Cut p (m+1) (b+1) i:=by
 have ib:i≤ b:=by
  have:=h.ab
  by_contra! e
  have eq:i=b+1:=by omega
  have f:=h.fresh
  rw [eq,g.left.Qz] at f
  omega
 have Qdp:∀ u,u< b+1→ B≤ Qb p u→ u< i:=by
  intro u ub hu
  by_contra! iu
  have le:=bound p ub
  have r:=h.Qbx iu ub
  have f:=h.fresh
  have:=g.asc i (u+1) (by omega) (by omega) (by omega) (by omega)
  omega
 have asc:Qje p B:=by
  intro u v uv vb hu hv
  have vi:=Qdp v vb hv
  rw [←h.Qbh vi] at hv ⊢
  rw [←h.Qbh (show u< i by omega)] at hu ⊢
  exact g.asc u v uv (by omega) hu hv
 refine ⟨⟨⟨?_,?_⟩,h.Qjy g.good,asc,?_,?_⟩,?_⟩
 · rw [←h.Qbx ib (by omega),g.left.Qz]
 · intro u v uv vb ul vl
   rw [←h.Qcw (show u< b+1 by omega)] at ul ⊢
   rw [←h.Qcw (show v< b+1 by omega)] at vl ⊢
   exact g.left.ord _ _ (Qci i uv) (Qe4 i vb) ul vl
 · intro u v w z uv vw wz zb hu hv hw hz
   have e:=h.Qcw (show u< b+1 by omega)
   have f:=h.Qcw (show v< b+1 by omega)
   have k:=h.Qcw (show w< b+1 by omega)
   have r:=h.Qcw zb
   rw [←e] at hu
   rw [←f] at hv ⊢
   rw [←k] at hw
   rw [←r] at hz ⊢
   exact g.gaps _ _ _ _ (Qci i uv) (Qci i vw) (Qci i wz) (Qe4 i zb) hu hv hw hz
 · intro u v uv vb hu
   rw [←h.Qcw (show u< b+1 by omega)] at hu
   rw [←h.Qcw (show v< b+1 by omega)]
   exact g.early _ _ ((Qci i).monotone uv) (Qe4 i vb) hu
 · intro m pk
   have pm:=pk.2
   have mi:=Qdp m pk.1 (by omega)
   refine ⟨mi,by omega,?_⟩
   intro u v mu ui iv vb
   have su:=asc.small pk hi (show m< u by omega) (by omega)
   have sv:=asc.small pk hi (show m< v by omega) vb
   have r:=g.gaps m u i (v+1) mu ui (by omega) (by omega)
    (by rw [h.Qbh mi]; omega) (by rw [h.Qbh ui]; omega)
    (by rw [h.fresh]; omega) (by rw [h.Qbx iv vb]; omega)
   rwa [h.Qbh ui,h.Qbx iv vb] at r
end LastCode
namespace LastCode
variable {b B l j i m:ℕ} {p:P (b+1)} {q:P (b+1+1)}
lemma Ins.Qgs (h:Ins i (b+1) p q) {r:ℕ} (rn:r< b+1+1) (ne:r≠i) :
 Qb q r=Qb p (down i r):=by
 have e:=h.Qcw (Qdm h.ab rn ne)
 rwa [up_down ne] at e
lemma down_lt {r s:ℕ} (t:r< s) (hr:r≠i) (hs:s≠i) :
 down i r< down i s:=by
 rw [←(Qci i).lt_iff_lt,up_down hr,up_down hs]
 exact t
lemma Ins.Qp9 (h:Ins i (b+1) p q) (lo:l< B) (hi:B≤ b)
 (g:Marked p B l) (pk:Qbz p m) (cut:Cut p (m+1) (b+1) i):Marked q B l:=by
 have ⟨mi,ib,sep⟩:=cut
 have ib':i≤ b:=by omega
 have pm:=pk.2
 have fresh:=h.fresh
 have low:∀ v,i< v→ v< b+1+1→ Qb q v< B:=by
  intro v iv vb
  cases v with
  | zero=>omega
  | succ v =>
    rw [h.Qbx (by omega) (by omega)]
    exact g.asc.small pk hi (by omega) (by omega)
 have near:∀ v,v< b+1+1→ B≤ Qb q v→ v≤ i:=by
  intro v vb big
  by_contra! gt
  have:=low v gt vb
  omega
 have away:∀ v,Qb q v< B→ v≠i:=by
  intro v small e; subst v; omega
 refine ⟨⟨by rw [h.Qbx ib' (by omega),g.left.Qz],?_⟩,
  (h.Qkb pk (Or.inr cut)).mp g.good,?_,?_,?_⟩
 · intro u v uv vb ul vl
   have nu:=away u (by omega)
   have nv:=away v (by omega)
   rw [h.Qgs (by omega) nu] at ul ⊢
   rw [h.Qgs (by omega) nv] at vl ⊢
   exact g.left.ord _ _ (down_lt uv nu nv) (Qdm ib' vb nv) ul vl
 · intro u v uv vb hu hv
   have vi:=near v vb hv
   rw [h.Qbh (show u< i by omega)] at hu ⊢
   rcases vi.eq_or_lt with e|lt
   · subst v
     rw [fresh]
     exact bound p (by omega)
   · rw [h.Qbh lt] at hv ⊢
     exact g.asc u v uv (by omega) hu hv
 · intro u v w z uv vw wz zb hu hv hw hz
   have wi:=near w (by omega) hw
   have nz:=away z hz
   rw [h.Qbh (show v< i by omega)] at hv ⊢
   rw [h.Qbh (show u< i by omega)] at hu
   rw [h.Qgs zb nz] at hz ⊢
   have zb':=Qdm h.ab zb nz
   rcases wi.eq_or_lt with e|lt
   · subst w
     have iz:i≤ down i z:=by unfold down; split<;> omega
     rcases lt_or_ge v m with vm|vm
     · exact g.gaps u v m _ uv vm (by omega) zb' hu hv (by omega) hz
     · have mv:m< v:=by
        by_contra! e
        have eq:v=m:=by omega
        subst v; omega
       exact sep _ _ mv vw iz zb'
   · rw [h.Qbh lt] at hw
     have wz':w< down i z:=by unfold down; split<;> omega
     exact g.gaps u v w _ uv vw wz' zb' hu hv hw hz
 · intro u v uv vb hu
   have ui:=near u (by omega) hu
   rcases lt_trichotomy v i with vi|vi|vi
   · rw [h.Qbh vi]
     rw [h.Qbh (show u< i by omega)] at hu
     exact g.early u v uv (by omega) hu
   · subst v; omega
   · cases v with
     | zero=>omega
     | succ v =>
       rw [h.Qbx (by omega) (by omega)]
       exact g.early m v (by omega) (by omega) (by omega)
def Qih (p:P (b+1)) (B l j:ℕ) :=
 Marked p B l∧∃ m,Qbz p m∧j+1≤ (slots p (m+1) (b+1)).card
def Qb3 (p:P (b+1)) (q:P (b+1+1)) (j:ℕ) :=
 ∃ m i,Qbz p m∧Cut p (m+1) (b+1) i∧Ins i (b+1) p q ∧
   (slots p i (b+1)).card=j+1
lemma Qb3.peak (h:Ins i (b+1) p q):Qbz q i :=
 ⟨Nat.lt_succ_of_le h.ab,by rw [h.fresh]⟩
lemma Qb3.Qku {p':P (b+1)} (h:Qb3 p q j) (g:Qb3 p' q j):p=p':=by
 obtain ⟨_,i,_,_,a,_⟩:=h
 obtain ⟨_,k,_,_,c,_⟩:=g
 have ik:=Qc6 (Qb3.peak a) (Qb3.peak c)
 subst k
 exact a.Ql6 c
lemma Qb3.Qkv {q':P (b+1+1)} (h:Qb3 p q j) (g:Qb3 p q' j):q=q':=by
 obtain ⟨m,i,t,u,a,e⟩:=h
 obtain ⟨m',k,t',v,c,f⟩:=g
 have:=Qc6 t t'
 subst m'
 have ik:=Qdl.unique (Or.inr u) (Or.inr v) (e.trans f.symm)
 subst k
 exact a.unique c
lemma Qpk (lo:l< B) (hi:B≤ b) (h:Qih p B l j) :
 ∃ q,Chain q B l j∧Qb3 p q j:=by
 obtain ⟨g,m,pk,hr⟩:=h
 obtain ⟨i,⟨cut,sz⟩,_⟩:=Qiz p _ _ (j+1) hr
 have c:Cut p (m+1) (b+1) i:=by
  rcases cut with eq|c
  · have e:slots p i (b+1)=∅:=by
     apply Finset.eq_empty_of_forall_notMem
     intro t ht
     obtain ⟨_,_,_⟩:=Qm.mp ht
     omega
    simp [e] at sz
  exact c
 obtain ⟨q,a⟩:=Qfy c.2.1.le le_rfl p
 exact ⟨q,⟨a.Qp9 lo hi g pk c,i,Qb3.peak a,a.Qgr.trans sz⟩,m,i,pk,c,a,sz⟩
lemma Qp6 (lo:l< B) (hi:B≤ b) (h:Chain q B l j) :
 ∃ p,Qih p B l j∧Qb3 p q j:=by
 obtain ⟨g,i,pk,sz⟩:=h
 obtain ⟨p,a⟩:=Qiy (Nat.le_of_lt_succ pk.1) le_rfl (Nat.succ.inj pk.2)
 obtain ⟨mp,c⟩:=a.Qp4 lo hi g
 obtain ⟨m,t⟩:=Qez p
 have eq:=a.Qgr.symm.trans sz
 have sub:=(show Qdl p (m+1) (b+1) i from Or.inr (c m t)).sub
 exact ⟨p,⟨mp,m,t,eq ▸ Finset.card_le_card sub⟩,m,i,t,c m t,a,eq⟩
theorem Qjh {α β:Type} (R:α→ β→ Prop)
 (f:∀ a,∃ b,R a b) (g:∀ b,∃ a,R a b)
 (left:∀ a a' b,R a b→ R a' b→ a=a')
 (right:∀ a b b',R a b→ R a b'→ b=b') :
 Nat.card α=Nat.card β:=by
 refine Nat.card_congr (Equiv.ofBijective (fun a=>(f a).choose) ⟨?_,?_⟩)
 · intro a a' e
   change (f a).choose=(f a').choose at e
   exact left _ _ _ (e ▸ (f a).choose_spec) (f a').choose_spec
 · intro b
   obtain ⟨a,h⟩:=g b
   exact ⟨a,right _ _ _ (f a).choose_spec h⟩
theorem Qma (lo:l< B) (hi:B≤ b) (j:ℕ) :
 Nat.card {p:P (b+1) // Qih p B l j} =
 Nat.card {q:P (b+1+1) // Chain q B l j}:=by
 apply Qjh (fun p q=>Qb3 p.val q.val j)
 · intro p
   obtain ⟨q,h,a⟩:=Qpk lo hi p.property
   exact ⟨⟨q,h⟩,a⟩
 · intro q
   obtain ⟨p,h,a⟩:=Qp6 lo hi q.property
   exact ⟨⟨p,h⟩,a⟩
 · exact fun _ _ _ h g=>Subtype.ext (Qb3.Qku h g)
 · exact fun _ _ _ h g=>Subtype.ext (Qb3.Qkv h g)
end LastCode
noncomputable section
namespace LastCode
variable {B b l k j c:ℕ} {p:P (b+1)}
lemma Qrp (g:Marked p B l) (pk:Qbz p j) (s:ℕ) :
 Qih p B l s↔s+1≤ (slots p (j+1) (b+1)).card:=by
 refine ⟨?_,fun e=>⟨g,j,pk,e⟩⟩
 rintro ⟨_,m,t,h⟩
 rwa [Qc6 t pk] at h
lemma Qnt (j:ℕ) :
 (Qih p B l j∧Qdi p j)↔Chain p B l j:=by
 refine ⟨fun h=>⟨h.1.1,h.2⟩,?_⟩
 rintro ⟨g,r⟩
 obtain ⟨m,t,e⟩:=r
 exact ⟨⟨g,m,t,e.ge⟩,m,t,e⟩
lemma Qot (j:ℕ) :
 (Qih p B l j∧¬ Qdi p j)↔Qih p B l (j+1):=by
 constructor
 · rintro ⟨⟨g,m,t,e⟩,ne⟩
   have z:(slots p (m+1) (b+1)).card≠j+1:=fun u=>ne ⟨m,t,u⟩
   exact ⟨g,m,t,by omega⟩
 · rintro ⟨g,m,t,e⟩
   refine ⟨⟨g,m,t,by omega⟩,?_⟩
   rintro ⟨r,tr,u⟩
   rw [Qc6 tr t] at u
   omega
def tails (B l c j:ℕ):=Nat.card {p:P (B+c+1) // Chain p B l j}
theorem Ql8 (lo:l< B) (c j:ℕ) :
 tails B l (c+1) j=tails B l c j+tails B l (c+1) (j+1):=by
 unfold tails
 rw [← Nat.add_assoc B c 1,← Qma lo (Nat.le_add_right B c),
     ← Qma lo (Nat.le_add_right B c) (j+1),Qea _ (fun p=>Qdi p j)]
 congr 1
 · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _=>Qnt j))
 · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _=>Qot j))
lemma Qpg (h:b< j):Nat.card {p:P (b+1) // Chain p B l j}=0:=by
 have:IsEmpty {p:P (b+1) // Chain p B l j}:=by
  constructor
  rintro ⟨p,_,m,_,eq⟩
  have:=Qh7 (m:=m) p
  omega
 exact Nat.card_of_isEmpty
def mult (c t:ℕ):ℕ :=
 if c=0 then (if t=0 then 1 else 0) else (t+(c-1)).choose (c-1)
lemma Qjx (c t:ℕ):mult (c+1) (t+1)=mult c (t+1)+mult (c+1) t:=by
 cases c with
 | zero=>simp [mult]
 | succ c =>
   simp only [mult,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
   rw [show t+1+(c+1)=(t+(c+1))+1 by omega,Nat.choose_succ_succ]
   rw [show t+1+c=t+(c+1) by omega]
def expand (l k c j:ℕ) :=
 ∑ t∈Finset.range (k+1),mult c t*Qbq (l+1+k) l (j+t)
theorem Qn5 (l k c j:ℕ) :
 expand l k (c+1) j=expand l k c j+expand l k (c+1) (j+1):=by
 unfold expand
 rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun t=>mult c t*Qbq (l+1+k) l (j+t)),
  Finset.sum_range_succ (fun t=>mult (c+1) t*Qbq (l+1+k) l (j+1+t))]
 have z:mult (c+1) 0=mult c 0:=by cases c<;> simp [mult]
 rw [Qky (show k< j+1+k by omega),mul_zero,add_zero,add_zero,z,add_right_comm _ _ (∑ t∈Finset.range k,_),
  ← Finset.sum_add_distrib]
 congr 1
 refine Finset.sum_congr rfl fun t _=>?_
 rw [Qjx,add_mul,show j+1+t=j+(t+1) by omega]
lemma expand_zero (h:k< j):expand l k c j=0:=by
 apply Finset.sum_eq_zero
 intro t _
 rw [Qky (show k< j+t by omega),mul_zero]
theorem Qgv (l k c j:ℕ):tails (l+1+k) l c j=expand l k c j:=by
 induction c generalizing j with
 | zero =>
   unfold tails
   have a:Nat.card {p:P (l+1+k+0+1) // Chain p (l+1+k) l j}=Qbq (l+1+k) l j :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _=>Qgp (by omega)))
   rw [a]
   simp [expand,mult]
 | succ c ih =>
   suffices aux:∀ n r:ℕ,l+1+k+(c+1)< r+n →
    tails (l+1+k) l (c+1) r=expand l k (c+1) r from
    aux (l+1+k+c+2) j (by omega)
   intro n
   induction n with
   | zero =>
     intro r h
     exact (Qpg (by omega)).trans (expand_zero (by omega)).symm
   | succ n rec =>
     intro r h
     rw [Ql8 (show l< l+1+k by omega),Qn5,ih,rec (r+1) (by omega)]
end LastCode
end
namespace LastCode
variable {d s:ℕ} {x x':P (d+1)}
def Qfb (x:P (d+1)) (s:ℕ) :=
 ∀ i k,s≤ i→ i< k→ k≤ d→ Qb x i< Qb x k
structure Layout (x:P (d+1)) (s:ℕ):Prop where
 hit:∃ i,i< s∧Qb x i=0
 inc:Qfb x s
lemma Layout.pos (h:Layout x s) {u:ℕ} (su:s≤ u) (ud:u≤ d):0< Qb x u:=by
 obtain ⟨i,is',z⟩:=h.hit
 by_contra! w
 have:=inj x (show u< d+1 by omega) (show i< d+1 by omega) (by omega)
 omega
theorem Qnf (f:ℕ→ ℕ) (sd:s≤ d)
 (bd:∀ i,i< s→ f i≤ d)
 (injf:∀ i j,i< s→ j< s→ f i=f j→ i=j) :
 ∃ x:P (d+1),Qfb x s∧∀ i,i< s→ Qb x i=f i:=by
 let U:=(Finset.range s).image f
 let V:=Finset.range (d+1) \ U
 have sub:U⊆Finset.range (d+1):=by
  intro i hi
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bd j (Finset.mem_range.mp hj)))
 have cu:U.card=s:=by
  refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range _)
  exact fun i hi j hj e=>injf _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
 have cv:V.card=d+1-s:=by
  unfold V
  rw [Finset.card_sdiff_of_subset sub,Finset.card_range,cu]
 let e:=V.orderEmbOfFin cv
 let g:=fun i:ℕ=>if h:s≤ i∧i≤ d then e ⟨i-s,by omega⟩ else f i
 have back:∀ i,s≤ i→ i≤ d→ g i∈V:=by
  intro i si ib
  unfold g; rw [dif_pos ⟨si,ib⟩]; exact V.orderEmbOfFin_mem cv _
 have ord:∀ i j,s≤ i→ i< j→ j≤ d→ g i< g j:=by
  intro i j si ij jd
  unfold g
  rw [dif_pos (show s≤ i∧i≤ d by omega),dif_pos (show s≤ j∧j≤ d by omega)]
  apply e.strictMono
  simp only [Fin.lt_def]; omega
 have front:∀ i,i< s→ g i=f i:=fun i hi=>dif_neg (by omega)
 have hb:∀ i,i< d+1→ g i< d+1:=by
  intro i hi
  rcases lt_or_ge i s with h|h
  · rw [front i h]; exact Nat.lt_succ_of_le (bd _ h)
  exact Finset.mem_range.mp (Finset.mem_sdiff.mp (back i h (by omega))).1
 have neq:∀ i j,i< j→ j< d+1→ g i≠g j:=by
  intro i j ij jb eq
  by_cases si:s≤ i
  · exact (ord i j si ij (by omega)).ne eq
  rw [front i (by omega)] at eq
  by_cases sj:s≤ j
  · exact (Finset.mem_sdiff.mp (back j sj (by omega))).2
     (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),eq⟩)
  rw [front j (by omega)] at eq
  exact ij.ne (injf i j (by omega) (by omega) eq)
 obtain ⟨y,hy⟩:=realize g hb (by
  intro i j hi hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (neq i j h hj eq)
  · exact h
  · exact False.elim (neq j i h hi eq.symm))
 refine ⟨y,?_,fun i hi=>(hy i (by omega)).trans (front i hi)⟩
 intro i j si ij jd
 rw [hy i (by omega),hy j (by omega)]
 exact ord _ _ si ij jd
theorem Qij (a:Qfb x s) (b:Qfb x' s)
 (e:∀ i,i< s→ Qb x i=Qb x' i):x=x':=by
 apply Qg6
 intro i
 induction i using Nat.strong_induction_on with
 | h i ih =>
   intro ib
   by_cases is':i< s
   · exact e i is'
   obtain ⟨j,jb,eq⟩:=Qew x' (bound x ib)
   obtain ⟨k,kb,f⟩:=Qew x (bound x' ib)
   have ji:¬j< i:=fun lt=>lt.ne (inj x jb ib ((ih j lt jb).trans eq))
   have ki:¬k< i:=fun lt=>lt.ne (inj x' kb ib ((ih k lt kb).symm.trans f))
   by_cases ij:i=j
   · subst j; exact eq.symm
   by_cases ik:i=k
   · subst k; exact f
   have:=a i k (by omega) (by omega) (by omega)
   have:=b i j (by omega) (by omega) (by omega)
   omega
end LastCode
namespace LastCode
variable {b d t B s:ℕ} {z:P (b+1)} {x:P (d+1)} {y:P (t+1)}
structure Sizes (b d t B s:ℕ):Prop where
 split:b=s+1+t
 size:b=B+1+d
 sd:s≤ d
structure Raw (z:P (b+1)) (B s:ℕ):Prop where
 front:∀ i,i< s→ B+1≤ Qb z i
 hit:∃ i,i< s∧Qb z i=B+1
 zero:Qb z s=0
def Qbn (x:P (d+1)) (B s v:ℕ) :=
 if v< B then v+1 else B+1+Qb x (s+(v-B))
structure Weave (z:P (b+1)) (x:P (d+1)) (y:P (t+1)) (B s:ℕ):Prop where
 sz:Sizes b d t B s
 lay:Layout x s
 first:∀ i,i< s→ Qb z i=B+1+Qb x i
 zero:Qb z s=0
 last:∀ r,r≤ t→ Qb z (s+1+r)=Qbn x B s (Qb y r)
lemma Sizes.bt (sz:Sizes b d t B s):B≤ t:=by
 obtain ⟨_,_,_⟩:=sz
 omega
lemma Sizes.index (sz:Sizes b d t B s) {v:ℕ} (bv:B≤ v) (vt:v≤ t) :
 s+(v-B)≤ d:=by obtain ⟨_,_,_⟩:=sz; omega
lemma Sizes.high (sz:Sizes b d t B s) (lay:Layout x s) {v:ℕ}
 (bv:B≤ v) (vt:v≤ t):B+1< Qbn x B s v:=by
 have:=lay.pos (Nat.le_add_right s _) (sz.index bv vt)
 rw [Qbn,if_neg (not_lt.mpr bv)]; omega
lemma Sizes.mon (sz:Sizes b d t B s) (lay:Layout x s) {u v:ℕ}
 (uv:u< v) (vt:v≤ t):Qbn x B s u< Qbn x B s v:=by
 by_cases bv:v< B
 · simp only [Qbn,if_pos bv,if_pos (show u< B by omega)]; omega
 by_cases bu:u< B
 · have:=sz.high lay (not_lt.mp bv) vt
   have e:Qbn x B s u=u+1:=if_pos bu
   rw [e]; omega
 have:=lay.inc (s+(u-B)) (s+(v-B)) (by omega) (by omega) (sz.index (not_lt.mp bv) vt)
 simp only [Qbn,if_neg bu,if_neg bv]
 omega
lemma Sizes.inj (sz:Sizes b d t B s) (lay:Layout x s) {u v:ℕ}
 (ut:u≤ t) (vt:v≤ t) (e:Qbn x B s u=Qbn x B s v):u=v:=by
 rcases lt_trichotomy u v with lt|lt|lt
 · exact False.elim ((sz.mon lay lt vt).ne e)
 · exact lt
 · exact False.elim ((sz.mon lay lt ut).ne e.symm)
lemma Weave.raw (w:Weave z x y B s):Raw z B s:=by
 obtain ⟨i,h,e⟩:=w.lay.hit
 exact ⟨fun j hj=>by rw [w.first j hj]; omega,
  ⟨i,h,by rw [w.first i h,e,add_zero]⟩,w.zero⟩
lemma Weave.unique (w:Weave z x y B s) {z':P (b+1)} (w':Weave z' x y B s) :
 z=z':=by
 have:=w.sz.split
 apply Qg6
 intro i ib
 rcases lt_trichotomy i s with h|h|h
 · rw [w.first i h,w'.first i h]
 · subst i; rw [w.zero,w'.zero]
 · obtain ⟨r,rt,eq⟩:∃ r,r≤ t∧i=s+1+r:=⟨i-(s+1),by omega,by omega⟩
   subst i
   rw [w.last r rt,w'.last r rt]
lemma Weave.factors (w:Weave z x y B s) {x':P (d+1)} {y':P (t+1)}
 (w':Weave z x' y' B s):x=x'∧y=y':=by
 have eq:x=x':=by
  apply Qij w.lay.inc w'.lay.inc
  intro i hi
  exact Nat.add_left_cancel ((w.first i hi).symm.trans (w'.first i hi))
 subst x'
 refine ⟨rfl,Qg6 ?_⟩
 intro i hi
 exact w.sz.inj w.lay (Nat.le_of_lt_succ (bound y hi)) (Nat.le_of_lt_succ (bound y' hi))
  ((w.last i (by omega)).symm.trans (w'.last i (by omega)))
theorem Qop (sz:Sizes b d t B s) (lay:Layout x s) (y:P (t+1)) :
 ∃ z:P (b+1),Weave z x y B s:=by
 have split:=sz.split
 have size:=sz.size
 have sd:=sz.sd
 let g:=fun i=>if i< s then B+1+Qb x i else if i=s then 0
  else Qbn x B s (Qb y (i-(s+1)))
 have front:∀ i,i< s→ g i=B+1+Qb x i:=fun i h=>if_pos h
 have mid:g s=0:=by simp [g]
 have back:∀ i,s< i→ g i=Qbn x B s (Qb y (i-(s+1))):=by
  intro i hi
  simp only [g,if_neg (show ¬i< s by omega),if_neg hi.ne']
 have bd:∀ i,i< b+1→ g i< b+1:=by
  intro i ib
  rcases lt_trichotomy i s with h|h|h
  · rw [front i h]; have:=bound x (show i< d+1 by omega); omega
  · subst i; rw [mid]; omega
  · rw [back i h,Qbn]
    have:=bound y (show i-(s+1)< t+1 by omega)
    split
    · omega
    · rename_i hi
      have e:=sz.index (not_lt.mp hi) (by omega)
      have:=bound x (Nat.lt_succ_of_le e)
      omega
 have sep:∀ i j,i< j→ j< b+1→ g i≠g j:=by
  intro i j ij jb eq
  rcases lt_trichotomy j s with h|h|h
  · rw [front j h,front i (by omega)] at eq
    exact ij.ne (inj x (by omega) (by omega) (by omega))
  · subst j; rw [mid,front i ij] at eq; omega
  · rw [back j h] at eq
    have v:=bound y (show j-(s+1)< t+1 by omega)
    rcases lt_trichotomy i s with r|r|r
    · rw [front i r,Qbn] at eq
      split at eq
      · omega
      · rename_i ge
        have e:=sz.index (not_lt.mp ge) (by omega)
        have u:=inj x (show i< d+1 by omega) (Nat.lt_succ_of_le e) (Nat.add_left_cancel eq)
        omega
    · subst i; rw [mid,Qbn] at eq; split at eq<;> omega
    · rw [back i r] at eq
      have u:=bound y (show i-(s+1)< t+1 by omega)
      have e:=sz.inj lay (Nat.le_of_lt_succ u) (Nat.le_of_lt_succ v) eq
      have:=inj y (by omega) (by omega) e
      omega
 obtain ⟨z,hz⟩:=realize g bd (by
  intro i j u v e
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (sep i j h v e)
  · exact h
  · exact False.elim (sep j i h u e.symm))
 refine ⟨z,sz,lay,fun i hi=>(hz i (by omega)).trans (front i hi),
  (hz s (by omega)).trans mid,?_⟩
 intro r rt
 rw [hz _ (by omega),back _ (by omega),Nat.add_sub_cancel_left]
theorem Qoo (sz:Sizes b d t B s) (r:Raw z B s) :
 ∃ (x:P (d+1)) (y:P (t+1)),Weave z x y B s:=by
 have split:=sz.split
 have size:=sz.size
 obtain ⟨x,inc,e⟩:=Qnf (fun i=>Qb z i-(B+1)) sz.sd
  (fun i hi=>by have:=bound z (show i< b+1 by omega); omega) (by
    intro i j u v eq
    have:=r.front i u
    have:=r.front j v
    exact inj z (by omega) (by omega) (by omega))
 have pre:∀ i,i< s→ Qb z i=B+1+Qb x i:=by
  intro i hi; rw [e i hi]; have:=r.front i hi; omega
 obtain ⟨h,hs,hit⟩:=r.hit
 have lay:Layout x s:=⟨⟨h,hs,by have:=pre h hs; omega⟩,inc⟩
 have one:∀ i,∃ v,i≤ t→ v≤ t∧Qb z (s+1+i)=Qbn x B s v:=by
  intro i
  by_cases it:i≤ t
  · have ib:s+1+i< b+1:=by omega
    have val:=bound z ib
    have ne:=inj z ib (show s< b+1 by omega)
    have zero:=r.zero
    by_cases sm:Qb z (s+1+i)≤ B
    · refine ⟨Qb z (s+1+i)-1,fun _=>⟨by have:=sz.bt; omega,?_⟩⟩
      rw [Qbn,if_pos (by omega)]; omega
    obtain ⟨k,kd,eq⟩:=Qew x (show Qb z (s+1+i)-(B+1)< d+1 by omega)
    have sk:s≤ k:=by
     by_contra! u
     have a:=pre k u
     have:=inj z ib (show k< b+1 by omega) (by omega)
     omega
    refine ⟨B+(k-s),fun _=>⟨by omega,?_⟩⟩
    rw [Qbn,if_neg (by omega),show s+(B+(k-s)-B)=k by omega]; omega
  · exact ⟨0,fun hi=>False.elim (it hi)⟩
 choose f hf using one
 obtain ⟨y,hy⟩:=realize (n:=t+1) f (fun i it=>Nat.lt_succ_of_le (hf i (by omega)).1)
  (by
    intro i j u v eq
    have a:=(hf i (by omega)).2
    have c:=(hf j (by omega)).2
    rw [eq] at a
    exact Nat.add_left_cancel (inj z (by omega) (by omega) (a.trans c.symm)))
 refine ⟨x,y,sz,lay,pre,r.zero,?_⟩
 intro i hi
 rw [hy i (by omega)]
 exact (hf i hi).2
end LastCode
namespace LastCode
open SkewGluing
variable {b d t B s l:ℕ} {z:P (b+1)} {x:P (d+1)} {y:P (t+1)}
lemma Weave.rel (w:Weave z x y B s) {i j:ℕ} (it:i≤ t) (jt:j≤ t) :
 Qb z (s+1+i)< Qb z (s+1+j)↔Qb y i< Qb y j:=by
 rw [w.last i it,w.last j jt]
 have u:=Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le it))
 have v:=Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le jt))
 refine ⟨fun lt=>?_,fun a=>w.sz.mon w.lay a v⟩
 rcases lt_trichotomy (Qb y i) (Qb y j) with h|h|h
 · exact h
 · rw [h] at lt; exact False.elim (lt_irrefl _ lt)
 · exact False.elim (lt_asymm lt (w.sz.mon w.lay h u))
lemma Weave.mark (w:Weave z x y B s) {i:ℕ} (it:i≤ t) :
 B+1< Qb z (s+1+i)↔B≤ Qb y i:=by
 rw [w.last i it]
 by_cases h:B≤ Qb y i
 · exact iff_of_true (w.sz.high w.lay h (Nat.le_of_lt_succ (bound y (by omega)))) h
 rw [Qbn,if_pos (by omega)]
 omega
lemma Weave.small (w:Weave z x y B s) (lo:l< B) {i:ℕ} (it:i≤ t) :
 Qb z (s+1+i)≤ l+1↔Qb y i≤ l:=by
 by_cases h:B≤ Qb y i
 · have:=(w.mark it).mpr h; omega
 rw [w.last i it,Qbn,if_pos (by omega)]
 omega
lemma Weave.Qz (w:Weave z x y B s) (lo:l< B):Qb z b=l+1↔Qb y t=l:=by
 rw [congrArg (Qb z) w.sz.split]
 by_cases h:B≤ Qb y t
 · have:=(w.mark (le_refl t)).mpr h; omega
 rw [w.last t le_rfl,Qbn,if_pos (by omega)]
 omega
lemma Weave.left (w:Weave z x y B s) (lo:l< B) :
 Left z (l+1)↔Left y l:=by
 have split:=w.sz.split
 constructor
 · rintro ⟨Qz,ord⟩
   refine ⟨(w.Qz lo).mp Qz,?_⟩
   intro i j ij jt il jl
   apply (w.rel (by omega) (by omega)).mp
   exact ord _ _ (by omega) (by omega) ((w.small lo (by omega)).mpr il)
    ((w.small lo (by omega)).mpr jl)
 · rintro ⟨Qz,ord⟩
   refine ⟨(w.Qz lo).mpr Qz,?_⟩
   intro i j ij jb il jl
   have si:s≤ i:=by
    by_contra! h
    have:=w.raw.front i h
    omega
   rcases si.eq_or_lt with eq|lt
   · subst i
     rw [w.zero]
     have e:=inj z (show j< b+1 by omega) (show s< b+1 by omega)
     have:=w.zero; omega
   obtain ⟨u,ut,rfl⟩:∃ u,u< t∧i=s+1+u:=⟨i-(s+1),by omega,by omega⟩
   obtain ⟨v,vt,rfl⟩:∃ v,v< t∧j=s+1+v:=⟨j-(s+1),by omega,by omega⟩
   exact (w.rel ut.le vt.le).mpr (ord u v (by omega) vt
    ((w.small lo ut.le).mp il) ((w.small lo vt.le).mp jl))
lemma Weave.tail_tests (w:Weave z x y B s) (S:Fin (b+1)) (hs:S.val=s) :
 (Clean (values z) (Tail S)↔Valid y) ∧
 (Qfp (values z) (Tail S) (B+1)↔Qje y B) ∧
 (Qc7 (values z) (Tail S) (B+1)↔Qkl y B):=by
 have split:=w.sz.split
 let f:Fin (t+1)→ Fin (b+1):=fun i=>⟨s+1+i.val,by omega⟩
 have mono:StrictMono f:=by
  intro i j h
  simp only [f,Fin.lt_def]; omega
 have mem:∀ i,Tail S i↔∃ j,f j=i:=by
  intro i
  unfold Tail
  constructor
  · intro si
    exact ⟨⟨i.val-(s+1),by omega⟩,Fin.ext (show s+1+(i.val-(s+1))=i.val by omega)⟩
  · rintro ⟨j,rfl⟩; simp only [f,Fin.lt_def]; omega
 have rel:∀ i j,values z (f i)< values z (f j)↔Qb y i.val< Qb y j.val:=by
  intro i j
  unfold values
  rw [←Qd z,← Qd z]
  exact w.rel (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
 have mark:∀ i,B+1< values z (f i)↔B≤ Qb y i.val:=by
  intro i
  unfold values
  rw [←Qd z]; exact w.mark (Nat.le_of_lt_succ i.isLt)
 have low:∀ i,values z (f i)≤ B+1↔Qb y i.val< B:=by
  intro i; rw [←not_lt,mark,not_le]
 have sel:Selection z (Tail S) y (OrderEmbedding.ofStrictMono f mono):=by
  refine ⟨mem,fun i j=>?_⟩
  have:=rel i j
  rw [Qd,Qd] at this
  exact this.symm
 refine ⟨sel.clean.symm,⟨?_,?_⟩,⟨?_,?_⟩⟩
 · intro a i j ij jt hi hj
   let u:Fin (t+1):=⟨i,by omega⟩
   let v:Fin (t+1):=⟨j,jt⟩
   exact (rel u v).mp (a _ _ ((mem _).mpr ⟨u,rfl⟩) ((mem _).mpr ⟨v,rfl⟩)
    (mono (show u< v from ij)) ((mark u).mpr hi) ((mark v).mpr hj))
 · intro a i j ti tj ij hi hj
   obtain ⟨u,rfl⟩:=(mem i).mp ti
   obtain ⟨v,rfl⟩:=(mem j).mp tj
   exact (rel u v).mpr (a _ _ (mono.lt_iff_lt.mp ij) v.isLt
    ((mark u).mp hi) ((mark v).mp hj))
 · intro a i j k r ij jk kr rt hi hj hk hr
   let I:Fin (t+1):=⟨i,by omega⟩
   let J:Fin (t+1):=⟨j,by omega⟩
   let K:Fin (t+1):=⟨k,by omega⟩
   let R:Fin (t+1):=⟨r,rt⟩
   exact (rel R J).mp (a _ _ _ _ ((mem _).mpr ⟨I,rfl⟩) ((mem _).mpr ⟨J,rfl⟩)
    ((mem _).mpr ⟨K,rfl⟩) ((mem _).mpr ⟨R,rfl⟩) (mono (show I< J from ij))
    (mono (show J< K from jk)) (mono (show K< R from kr))
    ((mark I).mpr hi) ((low J).mpr hj) ((mark K).mpr hk) ((low R).mpr hr))
 · intro a i j k r ti tj tk tr ij jk kr hi hj hk hr
   obtain ⟨I,rfl⟩:=(mem i).mp ti
   obtain ⟨J,rfl⟩:=(mem j).mp tj
   obtain ⟨K,rfl⟩:=(mem k).mp tk
   obtain ⟨R,rfl⟩:=(mem r).mp tr
   exact (rel R J).mpr (a _ _ _ _ (mono.lt_iff_lt.mp ij) (mono.lt_iff_lt.mp jk)
    (mono.lt_iff_lt.mp kr) R.isLt ((mark I).mp hi) ((low J).mp hj)
    ((mark K).mp hk) ((low R).mp hr))
end LastCode
namespace LastCode
open SkewGluing
variable {b d t B s l:ℕ} {z:P (b+1)} {x:P (d+1)} {y:P (t+1)}
lemma Weave.core (w:Weave z x y B s) {H S:Fin (b+1)}
 (anchor:values z H=B+1) (sp:S.val=s)
 (rise:Qfp (values z) (Tail S) (B+1)) :
 Clean (values z) (Core (values z) H S)↔Valid x:=by
 have size:=w.sz.size
 have sd:=w.sz.sd
 let f:Fin (d+1)→ Fin (b+1):=fun i=>z.symm ⟨B+1+(x i).val,by omega⟩
 have val:∀ i,values z (f i)=B+1+(x i).val:=by
  intro i; simp [f,values]
 have fi:∀ i:Fin (d+1),i.val< s→ (f i).val=i.val:=by
  intro i h
  have eq:=val i
  unfold values at eq
  rw [←Qd z,← Qd x] at eq
  exact inj z (f i).isLt (by omega) (eq.trans (w.first i h).symm)
 have big:∀ i:Fin (d+1),s≤ i.val→ B+1< values z (f i):=by
  intro i h
  rw [val,← Qd x]
  have:=w.lay.pos h (Nat.le_of_lt_succ i.isLt)
  omega
 have past:∀ i:Fin (d+1),s≤ i.val→ Tail S (f i):=by
  intro i si
  have eq:=val i
  unfold values at eq
  rw [←Qd z,← Qd x] at eq
  unfold Tail
  rcases lt_trichotomy (f i).val s with a|a|a
  · rw [w.first _ a] at eq
    have:=inj x (show (f i).val< d+1 by omega) i.isLt (Nat.add_left_cancel eq)
    omega
  · rw [a,w.zero] at eq; omega
  · omega
 have mono:StrictMono f:=by
  intro i j ij
  by_cases si:i.val< s
  · have:=fi i si
    by_cases sj:j.val< s
    · have:=fi j sj; omega
    · have:=past j (not_lt.mp sj)
      unfold Tail at this; omega
  · have a:=not_lt.mp si
    have c:s≤ j.val:=by omega
    have rel:=w.lay.inc _ _ a ij (Nat.le_of_lt_succ j.isLt)
    rw [Qd,Qd] at rel
    rcases lt_trichotomy (f i) (f j) with lt|eq|gt
    · exact lt
    · have u:=val i; rw [eq,val] at u; omega
    · have u:=rise _ _ (past j c) (past i a) gt (big j c) (big i a)
      rw [val,val] at u; omega
 have sel:Selection z (Core (values z) H S) x (OrderEmbedding.ofStrictMono f mono):=by
  constructor
  · intro i
    change Core (values z) H S i↔∃ j,f j=i
    constructor
    · intro a
      have ge:B+1≤ (z i).val:=by
       rcases a with pre|hi
       · rw [←Qd]; exact w.raw.front _ (by omega)
       · rw [anchor] at hi; exact hi.le
      let r:Fin (d+1):=⟨(z i).val-(B+1),by omega⟩
      refine ⟨x.symm r,z.injective (Fin.ext ?_)⟩
      change values z (f (x.symm r))=(z i).val
      rw [val,Equiv.apply_symm_apply]
      exact Nat.add_sub_of_le ge
    · rintro ⟨j,rfl⟩
      rcases lt_or_ge j.val s with a|a
      · exact Or.inl (by have:=fi j a; omega)
      · exact Or.inr (anchor.symm ▸ big j a)
  · intro i j
    change (x i).val< (x j).val↔values z (f i)< values z (f j)
    rw [val,val]; omega
 exact sel.clean.symm
theorem Weave.valid (w:Weave z x y B s) (lo:l< B) (left:Left z (l+1)) :
 Valid z↔Valid x∧Qje y B∧Qkl y B∧Valid y:=by
 obtain ⟨a,as',hit⟩:=w.raw.hit
 have split:=w.sz.split
 let H:Fin (b+1):=⟨a,by omega⟩
 let S:Fin (b+1):=⟨s,by omega⟩
 let Z:Fin (b+1):=Fin.last b
 have anchor:values z H=B+1:=(Qd z H).symm.trans hit
 have zero:values z S=0:=(Qd z S).symm.trans w.zero
 have Qz:values z Z=l+1:=(Qd z Z).symm.trans left.Qz
 have first:∀ i,i< S→ values z Z< values z i:=by
  intro i h
  have u:=w.raw.front i.val h
  rw [Qd] at u
  rw [Qz]; unfold values; omega
 have frame:Frame (values z) H S Z:=by
  refine ⟨fun _ _ e=>z.injective (Fin.ext e),fun i=>Fin.le_last i,as',
   show s< b by omega,by rw [zero,Qz]; omega,by rw [Qz,anchor]; omega,?_,?_⟩
  · intro i h gt
    have is':=h.lt_or_eq
    rcases is' with u|rfl
    · rw [anchor]; exact (w.raw.front i.val u).trans_eq (Qd z i)
    · omega
  · intro i j ij il jl
    rw [Qz] at il jl
    unfold values at *
    rw [←Qd z i,← Qd z j] at *
    rcases (Fin.le_last j).lt_or_eq with jb|jb
    · exact left.ord i.val j.val ij jb il jl
    · have eq:j.val=b:=congrArg Fin.val jb
      have ne:=left.ne (i:=i.val) (by omega)
      rw [eq,left.Qz]; omega
 obtain ⟨tail,rise,sep⟩:=w.tail_tests S rfl
 rw [Valid,Qde,Qqr frame first,anchor]
 constructor
 · rintro ⟨co,inc,Qb7,thin⟩
   exact ⟨(w.core anchor rfl inc).mp co,rise.mp inc,sep.mp Qb7,
    tail.mp ((collapse inc Qb7).mpr thin)⟩
 · rintro ⟨u,inc,Qb7,v⟩
   have a':=rise.mpr inc
   have c':=sep.mpr Qb7
   exact ⟨(w.core anchor rfl a').mpr u,a',c',(collapse a' c').mp (tail.mpr v)⟩
end LastCode
namespace LastCode
variable {b d t B s l j m:ℕ} {z:P (b+1)} {x:P (d+1)} {y:P (t+1)}
lemma Weave.rank (w:Weave z x y B s) (a:ℕ) :
 (slots y a t).card=(slots z (s+1+a) b).card:=by
 have split:=w.sz.split
 have iff:∀ i,i∈slots y a t↔s+1+i∈slots z (s+1+a) b:=by
  intro i; rw [Qm,Qm]
  constructor
  · rintro ⟨ai,it,c⟩
    refine ⟨by omega,by omega,?_⟩
    intro u v au ui iv vb
    obtain ⟨r,rt,rfl⟩:∃ r,r< t∧u=s+1+r:=⟨u-(s+1),by omega,by omega⟩
    obtain ⟨k,kt,rfl⟩:∃ k,k< t∧v=s+1+k:=⟨v-(s+1),by omega,by omega⟩
    exact (w.rel kt.le rt.le).mpr (c _ _ (by omega) (by omega) (by omega) kt)
  · rintro ⟨ai,it,c⟩
    refine ⟨by omega,by omega,?_⟩
    intro r k ar ri ik kt
    exact (w.rel kt.le (by omega)).mp (c (s+1+r) (s+1+k) (by omega)
     (by omega) (by omega) (by omega))
 refine Finset.card_bij (fun i _=>s+1+i) (fun i h=>(iff _).mp h)
  (fun i _ i' _ e=>Nat.add_left_cancel e) ?_
 intro r hr
 have:=(Qm.mp hr).1
 have eq:s+1+(r-(s+1))=r:=by omega
 exact ⟨r-(s+1),(iff _).mpr (by rwa [eq]),eq⟩
lemma Weave.above (w:Weave z x y B s) (lo:l< B) :
 Qft z (s+1+m) b (l+1)↔Qft y m t l:=by
 have split:=w.sz.split
 constructor
 · intro a r mr rt
   have:=a (s+1+r) (by omega) (by omega)
   have:=w.small lo rt.le
   omega
 · intro a i mi ib
   obtain ⟨r,rt,rfl⟩:∃ r,r< t∧i=s+1+r:=⟨i-(s+1),by omega,by omega⟩
   have:=a r (by omega) rt
   have:=w.small lo rt.le
   omega
lemma Weave.Qpp (w:Weave z x y B s) (pk:Qbz y m) :
 Qb z (s+1+m)=B+1+Qb x d:=by
 have a:=w.sz.split
 have c:=w.sz.size
 have bt:=w.sz.bt
 have e:Qb y m=t:=Nat.succ.inj pk.2
 rw [w.last m (Nat.le_of_lt_succ pk.1),e,Qbn,if_neg (not_lt.mpr bt),
  show s+(t-B)=d by omega]
lemma Weave.peak (w:Weave z x y B s) :
 Qbz z (s+1+m)↔Qbz y m∧Qb x d=d:=by
 have split:=w.sz.split
 have size:=w.sz.size
 constructor
 · rintro ⟨mb,eq⟩
   have pk:Qbz y m:=by
    refine ⟨by omega,?_⟩
    obtain ⟨r,rt,h⟩:=Qew y (show t< t+1 by omega)
    have:=bound y (show m< t+1 by omega)
    by_contra! ne
    have lt:=(w.rel (i:=m) (j:=r) (by omega) (by omega)).mpr (by omega)
    have:=bound z (show s+1+r< b+1 by omega)
    omega
   rw [w.Qpp pk] at eq
   exact ⟨pk,by omega⟩
 · rintro ⟨pk,eq⟩
   have:=pk.1
   refine ⟨by omega,?_⟩
   rw [w.Qpp pk,eq]; omega
lemma Weave.segment (w:Weave z x y B s) (lo:l< B) :
 Qf5 z b (l+1) j↔Qf5 y t l j∧Qb x d=d:=by
 have split:=w.sz.split
 constructor
 · rintro ⟨r,rb,pk,a,h⟩
   have sr:s< r:=by
    by_contra! u
    have:=a s u (by omega)
    rw [w.zero] at this
    omega
   obtain ⟨k,kt,rfl⟩:∃ k,k< t∧r=s+1+k:=⟨r-(s+1),by omega,by omega⟩
   obtain ⟨m,e⟩:=w.peak.mp pk
   refine ⟨⟨k,kt,m,(w.above lo).mp a,?_⟩,e⟩
   rw [w.rank,← Nat.add_assoc]; exact h
 · rintro ⟨⟨k,kt,m,a,h⟩,e⟩
   refine ⟨s+1+k,by omega,w.peak.mpr ⟨m,e⟩,(w.above lo).mpr a,?_⟩
   rw [Nat.add_assoc (s+1) k 1,← w.rank]; exact h
lemma Qp5 (lo:l< B) (bt:B≤ t) :
 Chain y B l j↔K y l j∧Qje y B∧Qkl y B:=by
 constructor
 · rintro ⟨g,r⟩
   exact ⟨g.Qrv lo bt r,g.asc,g.gaps⟩
 · rintro ⟨h,a,g⟩
   refine ⟨⟨h.1,h.2.2,a,g,?_⟩,K.Qke h⟩
   obtain ⟨m,mt,pk,ab,_⟩:=h.2.1
   intro u v uv vt hu
   by_contra! small
   have vm:v< m:=by
    by_contra! mv
    have:=ab v mv vt
    omega
   have Qz:=h.1.Qz
   have uvlt:u< v:=by
    by_contra! e
    have eq:u=v:=by omega
    subst u; omega
   have:=g u v m t uvlt vm mt (Nat.lt_succ_self t)
    hu (by omega) (by have:=pk.2; omega) (by omega)
   omega
theorem Weave.factor (w:Weave z x y B s) (lo:l< B) :
 K z (l+1) j↔Qqc x s∧Chain y B l j:=by
 rw [Qp5 lo w.sz.bt]
 constructor
 · rintro ⟨left,seg,v⟩
   obtain ⟨a,eq⟩:=(w.segment lo).mp seg
   obtain ⟨vx,asc,Qb7,vy⟩:=(w.valid lo left).mp v
   exact ⟨⟨vx,eq,w.lay.hit,w.lay.inc⟩,⟨(w.left lo).mp left,a,vy⟩,asc,Qb7⟩
 · rintro ⟨⟨vx,eq,_,_⟩,⟨left,seg,vy⟩,asc,Qb7⟩
   have a:=(w.left lo).mpr left
   exact ⟨a,(w.segment lo).mpr ⟨seg,eq⟩,(w.valid lo a).mpr ⟨vx,asc,Qb7,vy⟩⟩
end LastCode
namespace LastCode
variable {b t d B l s i j:ℕ} {z:P (b+1)}
def Qo8 (z:P (b+1)) (B s l j:ℕ):Prop:=K z (l+1) j∧Raw z B s
theorem Qml (sz:Sizes b d t B s) (lo:l< B) (j:ℕ) :
 Nat.card {z:P (b+1) // Qo8 z B s l j} =
  Qmx d s*Nat.card {y:P (t+1) // Chain y B l j}:=by
 unfold Qmx
 rw [←Nat.card_prod]
 apply Qjh (fun z xy=>Weave z.val xy.1.val xy.2.val B s)
 · intro z
   obtain ⟨x,y,w⟩:=Qoo sz z.property.2
   obtain ⟨u,v⟩:=(w.factor lo).mp z.property.1
   exact ⟨(⟨x,u⟩,⟨y,v⟩),w⟩
 · rintro ⟨⟨x,g⟩,⟨y,h⟩⟩
   have lay:Layout x s:=⟨g.2.2.1,g.2.2.2⟩
   obtain ⟨z,w⟩:=Qop sz lay y
   exact ⟨⟨z,(w.factor lo).mpr ⟨g,h⟩,w.raw⟩,w⟩
 · exact fun _ _ _ a c=>Subtype.ext (Weave.unique a c)
 · intro z x y a c
   obtain ⟨u,v⟩:=Weave.factors a c
   exact Prod.ext (Subtype.ext u) (Subtype.ext v)
lemma Qm4 (h:K z (l+1) j) (sb:s< b) (zero:Qb z s=0)
 (pre:∀ r,r< s→ B+1≤ Qb z r) (size:b=B+1+d):s≤ d:=by
 obtain ⟨m,mb,pk,above,_⟩:=h.2.1
 have sm:s< m:=by
  by_contra! u
  have:=above s u sb
  omega
 rw [←Finset.card_range s,← Finset.card_range d]
 apply Finset.card_le_card_of_injOn (fun r=>Qb z r-(B+1))
 · intro r hr
   have rs:=Finset.mem_range.mp hr
   have:=pre r rs
   have:=pk.2
   have:=bound z (show r< b+1 by omega)
   have:=inj z (show r< b+1 by omega) pk.1
   change Qb z r-(B+1)∈Finset.range d
   rw [Finset.mem_range]; omega
 · intro r hr k hk e
   have rs:=Finset.mem_range.mp hr
   have ks:=Finset.mem_range.mp hk
   have:=pre r rs
   have:=pre k ks
   change Qb z r-(B+1)=Qb z k-(B+1) at e
   exact inj z (by omega) (by omega) (by omega)
lemma Qo7 (size:b=B+1+d) :
 Qhc z l j d↔∃ a,a< d∧Qo8 z B (a+1) l j:=by
 constructor
 · rintro ⟨h,s,pos,sb,zero,r,rs,e,le⟩
   have eq:Qb z r=B+1:=by omega
   have pre:∀ u,u< s→ B+1≤ Qb z u:=fun u us=>eq ▸ le u us
   have sd:=Qm4 h sb zero pre size
   cases s with
   | zero=>omega
   | succ a=>exact ⟨a,by omega,h,pre,⟨r,rs,eq⟩,zero⟩
 · rintro ⟨a,ad,h,pre,⟨u,ua,e⟩,zero⟩
   exact ⟨h,a+1,by omega,by omega,zero,u,ua,by omega,fun v va=>by rw [e]; exact pre v va⟩
theorem Qnm (i l j d:ℕ) (di:d≤ i) :
 Qe8 i l j d =
  ∑ a∈Finset.range d,Qmx d (a+1)*tails (l+1+(i-d)) l (d-(a+1)) j:=by
 let B:=l+1+(i-d)
 have size:l+1+i+1=B+1+d:=by unfold B; omega
 have lo:l< B:=by unfold B; omega
 unfold Qe8
 rw [Qcp _ (fun a p=>a< d∧Qo8 p B (a+1) l j) d
  (by
    intro p
    rw [Qo7 size]
    exact exists_congr fun a=>by simp only [and_self_left])
  (by
    rintro p a c ⟨ad,_,u⟩ ⟨cd,_,v⟩
    have eq:=inj p (show a+1< l+1+i+1+1 by omega)
     (show c+1< l+1+i+1+1 by omega) (u.zero.trans v.zero.symm)
    omega)]
 refine Finset.sum_congr rfl fun a ha=>?_
 have ad:=Finset.mem_range.mp ha
 have sz:Sizes (l+1+i+1) d (B+(d-(a+1))) B (a+1) :=
  ⟨by omega,size,by omega⟩
 exact Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun _=>and_iff_right ad))
  (Qml sz lo j)
end LastCode
namespace LastCode
theorem Qi9:Qf8:=by
 intro i l j d _ di
 rw [Qnm i l j d di]
 simp only [Qgv,expand,weight,Finset.mul_sum,Finset.sum_mul]
 rw [Finset.sum_comm (s:=Finset.range d)]
 refine Finset.sum_congr rfl fun t _=>Finset.sum_congr rfl fun a ha=>?_
 have:=Finset.mem_range.mp ha
 have m:mult (d-(a+1)) t=multiplicity d (a+1) t:=by
  unfold mult multiplicity
  simp only [show d-(a+1)=0↔d=a+1 by omega]
 rw [m,mul_assoc]
theorem Qpz:Qii:=Qhg Qi9
theorem H1:Qnp:=Qno Qi9
open PowerSeries SkewRecurrences in
theorem Qgg :
 ∃ Y Z:S,HS*Y=HS-FS∧FS*Z=HS ∧
   (∀ j l,KS j l=FS*Y^j*Z^l)∧(∀ j,BS j=Y^j) :=
 Qm2 Qpz
end LastCode
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
open SkewSlots (top bot J Qdc)
variable {n b j:ℕ}
lemma Ins.Qqw {p:P b} {q:P (b+1)} (h:Ins 0 0 p q) (m:ℕ) :
 (slots p (m+1) b).card=(slots q (m+1+1) (b+1)).card:=by
 have iff:∀ i,i∈slots p (m+1) b↔i+1∈slots q (m+1+1) (b+1):=by
  intro i
  rw [Qm,Qm]
  constructor
  · rintro ⟨mi,ib,s⟩
    refine ⟨by omega,by omega,?_⟩
    intro u v um ui iv vb
    cases u with
    | zero=>omega
    | succ u =>
      cases v with
      | zero=>omega
      | succ v =>
        rw [h.front (by omega),h.front (by omega)]
        exact Nat.succ_lt_succ (s u v (by omega) (by omega) (by omega) (by omega))
  · rintro ⟨mi,ib,s⟩
    refine ⟨by omega,by omega,?_⟩
    intro u v mu ui iv vb
    have e:=s (u+1) (v+1) (by omega) (by omega) (by omega) (by omega)
    rw [h.front (by omega),h.front (by omega)] at e
    omega
 refine Finset.card_bij (fun i _=>i+1) (fun i hi=>(iff i).mp hi)
  (fun i _ j _ eq=>by omega) ?_
 intro i hi
 cases i with
 | zero=>have:=(Qm.mp hi).1; omega
 | succ i=>exact ⟨i,(iff i).mpr hi,rfl⟩
def Free (q:P (n+1)) (j:ℕ):=Valid q∧Nat.card (Qdc q)=j+1
def Qgc (n j:ℕ):=Nat.card {q:P (n+1+1) //
 (Free q j∧Qb q 0≠0)∧Qb q (n+1)≠0}
def DS (j:ℕ):S:=mk fun n=>(Qgc n j:ℤ)
lemma bot_eq {q:P (n+1)} {i:ℕ} (hi:i< n+1) (e:Qb q i=0) :
 (bot q).val=i:=inj q (bot q).isLt hi (by rw [e]; simp [Qd,bot])
theorem Qq5 (n j:ℕ) :
 Qd5 (n+1) j false =
  Nat.card {q:P (n+1+1) // Free q j∧Qb q 0=0}:=by
 apply Qem (Nat.zero_le _) (Nat.zero_le _) _ _ (fun _ h=>h.2)
 intro p q h
 have hp:=Qh2 p
 have hq:Qbz q ((top p).val+1) :=
  ⟨by omega,by rw [h.front hp.1,hp.2]⟩
 have eq:=Qhv hq
 have low:=bot_eq (by omega) h.fresh
 have s:=h.Qqw (top p).val
 rw [Qej,eq,Qej] at s
 have t:bot q≤ top q:=by rw [Fin.le_def]; omega
 rw [Qeb,Free,SkewSlots.Qlx q t,← s,h.Qh5,h.fresh]
 simp
theorem Qqe (n j:ℕ) :
 Qd5 (n+1) j false =
  Nat.card {q:P (n+1+1) // (Free q j∧Qb q 0≠0)∧Qb q (n+1)=0}:=by
 apply Qem le_rfl (Nat.zero_le _) _ _ (fun _ h=>h.2)
 intro p q h
 have raised:∀ i,i< n+1→ Qb q i=Qb p i+1:=fun i hi=>by
  rw [h.last hi]; simp [up]
 have hp:=Qh2 p
 have hq:Qbz q (top p).val :=
  ⟨by omega,by rw [raised _ hp.1,hp.2]⟩
 have eq:=Qhv hq
 have low:=bot_eq (by omega) h.fresh
 have t:top q< bot q:=by rw [Fin.lt_def]; omega
 have s:J q=J p+1:=by
  rw [←Qej q,← eq,Qep q hp.1,h.Qj8,Qej]
  intro r _ rb
  rw [h.fresh,raised r rb]; omega
 rw [Qeb,Free,SkewSlots.Qlt q t,s,h.Qgt (Or.inl (by omega)),
  h.fresh,raised 0 (by omega)]
 simp
theorem Qmr (n j:ℕ) :
 Nat.card {q:P (n+1+1) // Free q j} =
  Qgc n j+2*Qd5 (n+1) j false:=by
 rw [Qea _ (fun q=>Qb q 0=0),← Qq5,
  Qea _ (fun q=>Qb q (n+1)=0),← Qqe]
 unfold Qgc
 simp only [ne_eq]; omega
lemma Qp1 (n j:ℕ) :
 coeff n (CS false j-BS j+BS (j+1)) =
 (Nat.card {q:P (n+1) // Valid q∧0< n∧Nat.card (Qdc q)=j+1}:ℤ):=by
 rw [SkewSlots.Qnh (n:=n) Valid j,map_add,map_sub,Qqy,Qqy,CS,
  coeff_mk,coeff_mk,coeff_mk]
 have e:Qd5 (n+1) j false=Nat.card {q:P (n+1) // Valid q∧J q=j} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _=>Qeb)
 rw [e]
theorem Qfi (j:ℕ) :
 X*(DS j+2*CS false j)=CS false j-BS j+BS (j+1):=by
 ext n
 rw [Qp1]
 cases n with
 | zero=>simp
 | succ n =>
   rw [coeff_succ_X_mul,two_mul,map_add,map_add,DS,CS,coeff_mk,coeff_mk]
   simp only [Nat.succ_pos,true_and]
   change _=(Nat.card {q:P (n+1+1) // Free q j}:ℤ)
   rw [Qmr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two_mul]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
lemma Qmn {f g:S} (h:X*f=X*g):f=g:=by
 ext n
 have e:=congrArg (coeff (n+1)) h
 rwa [coeff_succ_X_mul,coeff_succ_X_mul] at e
theorem Qko :
 ∃ Y Z:S,HS*Y=HS-FS∧FS*Z=HS ∧
 (∀ j l,KS j l=FS*Y^j*Z^l) ∧
 (∀ j,CS false j=FS*Y^j)∧(∀ j,DS j=DS 0*Y^j):=by
 obtain ⟨Y,Z,h,z,k,b⟩:=Qgg
 have a:∀ j,CS false j=FS*Y^j:=by
  intro j
  simpa only [Qfz,pow_zero,mul_one] using k j 0
 refine ⟨Y,Z,h,z,k,a,fun j=>?_⟩
 have e:=Qfi j
 have f:=Qfi 0
 rw [a,b,b,pow_succ] at e
 simp only [a,b,pow_zero,mul_one] at f
 apply Qmn
 calc
  _=X*(DS j+2*(FS*Y^j))-2*X*FS*Y^j:=by ring
  _=(X*(DS 0+2*FS))*Y^j-2*X*FS*Y^j:=by rw [e,f]; ring
  _=_:=by ring
theorem Qqp (l i j:ℕ) :
 Qbq (l+1+1+i) (l+1) j =
  Qbq (l+1+i) l j+Qbq (l+1+1+i) (l+1) (j+1):=by
 obtain ⟨Y,Z,h,z,k,_⟩:=Qgg
 have e:KS j (l+1)=KS j l+KS (j+1) (l+1):=by
  rw [k,k,k,pow_succ,pow_succ]
  calc
   _=(FS*Z)*Y^j*Z^l:=by ring
   _=(FS+HS*Y)*Y^j*Z^l:=by rw [z,h]; ring
   _=_:=by rw [←z]; ring
 have t:=congrArg (coeff i) e
 simp only [KS,map_add,coeff_mk] at t
 exact_mod_cast t
theorem Qqn (l i c j:ℕ) :
 tails (l+1+i) l c j=Qbq (l+c+1+i) (l+c) j:=by
 induction c generalizing j with
 | zero =>
   unfold tails
   exact Nat.card_congr (Equiv.subtypeEquivRight fun _=>Qgp (by omega))
 | succ c ih =>
   suffices aux:∀ n r:ℕ,i< r+n →
    tails (l+1+i) l (c+1) r=Qbq (l+c+1+1+i) (l+c+1) r from
    aux (i+1) j (by omega)
   intro n
   induction n with
   | zero =>
     intro r hr
     rw [Qgv,expand_zero (by omega),Qky (by omega)]
   | succ n recu =>
     intro r hr
     rw [Ql8 (by omega),ih,recu (r+1) (by omega),Qqp (l+c) i r]
theorem Qo6 (l i c j:ℕ) :
 Qbq (l+c+1+i) (l+c) j =
  ∑ t∈Finset.range (i+1),mult c t*Qbq (l+1+i) l (j+t):=by
 rw [←Qqn,Qgv]; rfl
def Qe1 (a:ℕ→ S) (w:ℕ→ ℕ):S :=
 mk fun n=>∑ j∈Finset.range (n+1),(w j:ℤ)*coeff n (a j)
theorem Qrh (c:ℕ) :
 Qe1 (CS false) (mult c)=KS 0 c:=by
 ext n
 have e:=Qo6 0 n c 0
 simp only [zero_add,Qnb,add_comm 1 n] at e
 simp only [Qe1,CS,KS,coeff_mk,e,Nat.cast_sum,Nat.cast_mul]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
lemma Qnd:IsUnit FS:=by
 apply PowerSeries.isUnit_iff_constantCoeff.mpr
 rw [Qh1.2.2.1,map_add,map_one,map_mul,constantCoeff_X,zero_mul,add_zero]
 exact isUnit_one
lemma Qdu (n j:ℕ) (h:n< j):coeff n (CS false j)=0:=by
 rw [←Qfz,KS,coeff_mk,Qky (l:=0) h,Nat.cast_zero]
theorem Qkp :
 ∃ U:S,(∀ j,DS j=U*CS false j) ∧
   HS*(X*(U+2))=HS-1:=by
 obtain ⟨Y,Z,h,z,k,a,d⟩:=Qko
 obtain ⟨U,u⟩:=(show FS∣DS 0 from Qnd.dvd)
 have r:∀ j,DS j=U*CS false j:=by
  intro j
  rw [d,u,a]; ring
 refine ⟨U,r,?_⟩
 have f:CS false 0=FS:=by rw [a,pow_zero,mul_one]
 have g:=Qfi 0
 have b:BS 1=Y:=by
  exact by
   obtain ⟨y,_,_,_,ky,by'⟩:=Qgg
   have e:=ky 1 0
   rw [Qfz,pow_zero,mul_one,pow_one,a,pow_one] at e
   rw [by',pow_one,← Qnd.mul_right_inj.mp e]
 rw [r,f,b,Qh1.2.2.2] at g
 apply Qnd.mul_left_inj.mp
 calc
  _=HS*(X*(U*FS+2*FS)):=by ring
  _=HS*(FS-1)+HS*Y:=by rw [g,mul_add]
  _=_:=by rw [h]; ring
lemma Qju {a:ℕ→ S} (ha:∀ n j,n< j→ coeff n (a j)=0)
 (U:S) (n j:ℕ) (h:n< j):coeff n (U*a j)=0:=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
  (fun i k=>coeff i U*coeff k (a j))]
 exact Finset.sum_eq_zero fun i _=>by rw [ha _ _ (by omega),mul_zero]
lemma Qmb {a:ℕ→ S} (ha:∀ n j,n< j→ coeff n (a j)=0)
 (w:ℕ→ ℕ) {n N:ℕ} (hn:n< N) :
 coeff n (Qe1 a w) =∑j∈Finset.range N,(w j:ℤ)*coeff n (a j):=by
 rw [Qe1,coeff_mk]
 apply Finset.sum_subset (Finset.range_mono hn)
 intro j _ h
 rw [Finset.mem_range] at h
 rw [ha _ _ (by omega),mul_zero]
theorem Qrx {U:S} (r:∀ j,DS j=U*CS false j) (w:ℕ→ ℕ) :
 Qe1 DS w=U*Qe1 (CS false) w:=by
 ext n
 rw [Qe1,coeff_mk,coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ
   (fun i k=>coeff i U*coeff k (Qe1 (CS false) w))]
 have h:∀ i,coeff (n-i) (Qe1 (CS false) w) =
  ∑ j∈Finset.range (n+1),(w j:ℤ)*coeff (n-i) (CS false j) :=
  fun i=>Qmb Qdu w (by omega)
 simp only [h,Finset.mul_sum]
 rw [Finset.sum_comm (s:=Finset.range (n+1)) (t:=Finset.range (n+1))]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [r,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x k=>coeff x U*coeff k (CS false i)),Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _=>mul_left_comm _ _ _
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
open OMA.S_oeis_a022558 (AvoidsPattern)
def rows (a:ℕ→ ℕ→ ℕ) (w:ℕ→ ℕ→ ℕ) (n:ℕ):ℕ :=
 ∑ d∈Finset.range (n+1),∑ j∈Finset.range (n-d+1),w d j*a (n-d) j
def Qgz (n j:ℕ):=Qd5 (n+1) j false
def Qdf (w:ℕ→ ℕ→ ℕ) (j:ℕ):S:=mk fun d=>(w d j:ℤ)
lemma Ql9 (a:ℕ→ ℕ→ ℕ) (A:ℕ→ S)
 (eq:∀ n j,coeff n (A j)=(a n j:ℤ))
 (van:∀ n j,n< j→ coeff n (A j)=0)
 (w:ℕ→ ℕ→ ℕ) (N:ℕ) :
 ∃ u:S,mk (fun n=>(rows a w n:ℤ)) =
   (∑ j∈Finset.range N,Qdf w j*A j)+X^N*u:=by
 suffices h:X^N∣mk (fun n=>(rows a w n:ℤ)) -
  ∑ j∈Finset.range N,Qdf w j*A j by
  obtain ⟨u,e⟩:=h
  exact ⟨u,sub_eq_iff_eq_add'.mp e⟩
 rw [X_pow_dvd_iff]
 intro n hn
 rw [map_sub,coeff_mk,map_sum,sub_eq_zero]
 have conv (j:ℕ):coeff n (Qdf w j*A j) =
  ∑ d∈Finset.range (n+1),(w d j:ℤ)*coeff (n-d) (A j):=by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
   (fun d t=>coeff d (Qdf w j)*coeff t (A j))]
  simp only [Qdf,coeff_mk]
 simp only [conv,rows,Nat.cast_sum,Nat.cast_mul]
 rw [Finset.sum_comm (s:=Finset.range N)]
 refine Finset.sum_congr rfl fun d _=>?_
 rw [←Qmb van (w d) (show n-d< N by omega)]
 simp only [Qe1,coeff_mk,eq]
def H2 : Prop :=
 let C₀:=fun (n:ℕ) (p:Equiv.Perm (Fin n)) =>
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]
 let J:=fun (n:ℕ) (p:Equiv.Perm (Fin (n+1))) =>
  Nat.card {i:Fin (n+1) // p.symm (Fin.last n)< i ∧
   ∀ u v,p.symm (Fin.last n)< u→ u< i→ i≤ v→ p v< p u}
 let A:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j}:ℤ)
 let B:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j ∧
    p.symm (Fin.last n)≤ p.symm 0}:ℤ)
 ∀ E : ℕ → ℕ→ ℕ→ ℤ,
   (∀ k m w,E k m w=(Nat.card {p:Equiv.Perm (Fin (k+1+m)) //
     AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]∧(∀ i:Fin (k+1+m),i.val=k+m→ (p i).val=k) ∧
     (∀ i j,i< j→ (p i).val< k→ (p j).val< k→ p i< p j) ∧
     (∀ i j:Fin (k+1+m),j.val=i.val+1→ (p i).val< k→ k≤ (p j).val) ∧
     (∀ i:Fin (k+1+m),i.val=0→ k≤ (p i).val) ∧
     (∀ i:Fin (k+1+m),i.val+2=k+1+m→ k≤ (p i).val) ∧
     w≤ k+1+m∧∀ i j:Fin (k+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   ∀ k w N:ℕ,
     let e:=fun r=>mk fun n=>E r (n+1) w
     ∃ (r:ℕ→ PowerSeries ℤ) (u v:PowerSeries ℤ),
       e (k+1)=(∑ j∈Finset.range N,r j*A j)+X^N*u ∧
       X * (e (k+2)+2*e (k+1)) =
         (∑ j∈Finset.range N,r j*(A j-B j+B (j+1)))+X^N*v
def Qlg:Prop :=
 ∀ E : ℕ→ ℕ→ ℕ→ ℤ,
   (∀ k m w,E k m w=(Nat.card {p:Equiv.Perm (Fin (k+1+m)) //
     AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]∧(∀ i:Fin (k+1+m),i.val=k+m→ (p i).val=k) ∧
     (∀ i j,i< j→ (p i).val< k→ (p j).val< k→ p i< p j) ∧
     (∀ i j:Fin (k+1+m),j.val=i.val+1→ (p i).val< k→ k≤ (p j).val) ∧
     (∀ i:Fin (k+1+m),i.val=0→ k≤ (p i).val) ∧
     (∀ i:Fin (k+1+m),i.val+2=k+1+m→ k≤ (p i).val) ∧
     w≤ k+1+m∧∀ i j:Fin (k+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   ∀ k w:ℕ,∃ R:ℕ→ ℕ→ ℕ,∀ n,
     E (k+1) (n+1) w=(rows Qgz R n:ℤ) ∧
     E (k+2) (n+1) w=(rows Qgc R n:ℤ)
theorem Qjs (pair:Qlg):H2:=by
 intro E e k w N
 obtain ⟨R,h⟩:=pair E e k w
 obtain ⟨U,r,_⟩:=Qkp
 have van:∀ n j,n< j→ coeff n (DS j)=0:=by
  intro n j hj
  rw [r]; exact Qju Qdu U n j hj
 obtain ⟨u,p⟩:=Ql9 Qgz (CS false)
  (fun n j=>by rw [CS,coeff_mk]; rfl) Qdu R N
 obtain ⟨v,q⟩:=Ql9 Qgc DS (fun n j=>by rw [DS,coeff_mk]) van R N
 let A:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:P (n+1) // Valid p∧SkewSlots.J p=j}:ℤ)
 have a:A=CS false:=by
  funext j
  ext n
  rw [CS]
  simp only [A,coeff_mk]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _=>Qeb.symm)
 let B:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:P (n+1) // Valid p∧SkewSlots.J p=j ∧
    SkewSlots.top p≤ SkewSlots.bot p}:ℤ)
 have b:B=BS:=funext fun j=>(Qqy j).symm
 refine ⟨Qdf R,u,X*(v+2*u),?_,?_⟩
 · change mk (fun n=>E (k+1) (n+1) w)=(∑ j∈Finset.range N,Qdf R j*A j)+_
   rw [a,funext (fun n=>(h n).1),p]
 · change X*(mk (fun n=>E (k+2) (n+1) w)+2*mk (fun n=>E (k+1) (n+1) w)) =
    (∑ j∈Finset.range N,Qdf R j*(A j-B j+B (j+1)))+_
   rw [a,b,funext (fun n=>(h n).1),funext (fun n=>(h n).2),p,q]
   have s:(∑ j∈Finset.range N,Qdf R j*(CS false j-BS j+BS (j+1))) =
    X*((∑ j∈Finset.range N,Qdf R j*DS j) +
    2*∑ j∈Finset.range N,Qdf R j*CS false j):=by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [←Qfi]; ring
   rw [s]; ring
end LastCode
end
noncomputable section
namespace LastCode
variable {b B l j i m:ℕ} {p:P (b+1)} {q:P (b+1+1)}
structure Pinned (x:P (b+1)) (B l:ℕ):Prop where
 left:Left x l
 good:Valid x
 asc:Qje x B
 gaps:Qkl x B
 firstHigh:l< Qb x 0
 lastHigh:l< Qb x (b-1)
def Qd4 (x:P (b+1)) (B l j:ℕ):=Pinned x B l∧Qdi x j
lemma Ins.Qp3 (h:Ins i (b+1) p q) (lo:l< B) (hi:B≤ b)
 (g:Pinned q B l):Pinned p B l∧∀ m,Qbz p m→ Cut p (m+1) (b+1) i:=by
 have ib:i≤ b:=by
  have:=h.ab
  by_contra! e
  have eq:i=b+1:=by omega
  have f:=h.fresh
  rw [eq,g.left.Qz] at f
  omega
 have Qdp:∀ u,u< b+1→ B≤ Qb p u→ u< i:=by
  intro u ub hu
  by_contra! iu
  have le:=bound p ub
  have r:=h.Qbx iu ub
  have f:=h.fresh
  have:=g.asc i (u+1) (by omega) (by omega) (by omega) (by omega)
  omega
 have asc:Qje p B:=by
  intro u v uv vb hu hv
  have vi:=Qdp v vb hv
  rw [←h.Qbh vi] at hv ⊢
  rw [←h.Qbh (show u< i by omega)] at hu ⊢
  exact g.asc u v uv (by omega) hu hv
 refine ⟨⟨⟨?_,?_⟩,h.Qjy g.good,asc,?_,?_,?_⟩,?_⟩
 · rw [←h.Qbx ib (by omega),g.left.Qz]
 · intro u v uv vb ul vl
   rw [←h.Qcw (show u< b+1 by omega)] at ul ⊢
   rw [←h.Qcw (show v< b+1 by omega)] at vl ⊢
   exact g.left.ord _ _ (Qci i uv) (Qe4 i vb) ul vl
 · intro u v w z uv vw wz zb hu hv hw hz
   have e:=h.Qcw (show u< b+1 by omega)
   have f:=h.Qcw (show v< b+1 by omega)
   have k:=h.Qcw (show w< b+1 by omega)
   have r:=h.Qcw zb
   rw [←e] at hu
   rw [←f] at hv ⊢
   rw [←k] at hw
   rw [←r] at hz ⊢
   exact g.gaps _ _ _ _ (Qci i uv) (Qci i vw) (Qci i wz) (Qe4 i zb) hu hv hw hz
 · obtain ⟨m,pk⟩:=Qez p
   have:=pk.2
   have mi:=Qdp m pk.1 (by omega)
   rw [←h.Qbh (show 0< i by omega)]
   exact g.firstHigh
 · obtain ⟨m,pk⟩:=Qez p
   have:=pk.2
   have mi:=Qdp m pk.1 (by omega)
   by_cases e:i=b
   · subst i
     by_cases u:m=b-1
     · rw [←u]; omega
     have f:=g.gaps m (b-1) b (b+1) (by omega) (by omega) (by omega)
      (by omega) (by rw [h.Qbh mi]; omega)
      (by rw [h.Qbh (by omega)]; exact asc.small pk hi (by omega) (by omega))
      (by rw [h.fresh]; omega) (by rw [g.left.Qz]; omega)
     rwa [g.left.Qz,h.Qbh (by omega)] at f
   · rw [←h.Qbx (show i≤ b-1 by omega) (by omega),Nat.sub_add_cancel (by omega)]
     simpa using g.lastHigh
 · intro m pk
   have pm:=pk.2
   have mi:=Qdp m pk.1 (by omega)
   refine ⟨mi,by omega,?_⟩
   intro u v mu ui iv vb
   have su:=asc.small pk hi (show m< u by omega) (by omega)
   have sv:=asc.small pk hi (show m< v by omega) vb
   have r:=g.gaps m u i (v+1) mu ui (by omega) (by omega)
    (by rw [h.Qbh mi]; omega) (by rw [h.Qbh ui]; omega)
    (by rw [h.fresh]; omega) (by rw [h.Qbx iv vb]; omega)
   rwa [h.Qbh ui,h.Qbx iv vb] at r
lemma Ins.Qp8 (h:Ins i (b+1) p q) (lo:l< B) (hi:B≤ b)
 (g:Pinned p B l) (pk:Qbz p m) (cut:Cut p (m+1) (b+1) i):Pinned q B l:=by
 have ⟨mi,ib,sep⟩:=cut
 have ib':i≤ b:=by omega
 have pm:=pk.2
 have fresh:=h.fresh
 have low:∀ v,i< v→ v< b+1+1→ Qb q v< B:=by
  intro v iv vb
  cases v with
  | zero=>omega
  | succ v =>
    rw [h.Qbx (by omega) (by omega)]
    exact g.asc.small pk hi (by omega) (by omega)
 have near:∀ v,v< b+1+1→ B≤ Qb q v→ v≤ i:=by
  intro v vb big
  by_contra! gt
  have:=low v gt vb
  omega
 have away:∀ v,Qb q v< B→ v≠i:=by
  intro v small e; subst v; omega
 refine ⟨⟨by rw [h.Qbx ib' (by omega),g.left.Qz],?_⟩,
  (h.Qkb pk (Or.inr cut)).mp g.good,?_,?_,?_,?_⟩
 · intro u v uv vb ul vl
   have nu:=away u (by omega)
   have nv:=away v (by omega)
   rw [h.Qgs (by omega) nu] at ul ⊢
   rw [h.Qgs (by omega) nv] at vl ⊢
   exact g.left.ord _ _ (down_lt uv nu nv) (Qdm ib' vb nv) ul vl
 · intro u v uv vb hu hv
   have vi:=near v vb hv
   rw [h.Qbh (show u< i by omega)] at hu ⊢
   rcases vi.eq_or_lt with e|lt
   · subst v
     rw [fresh]
     exact bound p (by omega)
   · rw [h.Qbh lt] at hv ⊢
     exact g.asc u v uv (by omega) hu hv
 · intro u v w z uv vw wz zb hu hv hw hz
   have wi:=near w (by omega) hw
   have nz:=away z hz
   rw [h.Qbh (show v< i by omega)] at hv ⊢
   rw [h.Qbh (show u< i by omega)] at hu
   rw [h.Qgs zb nz] at hz ⊢
   have zb':=Qdm h.ab zb nz
   rcases wi.eq_or_lt with e|lt
   · subst w
     have iz:i≤ down i z:=by unfold down; split<;> omega
     rcases lt_or_ge v m with vm|vm
     · exact g.gaps u v m _ uv vm (by omega) zb' hu hv (by omega) hz
     · have mv:m< v:=by
        by_contra! e
        have eq:v=m:=by omega
        subst v; omega
       exact sep _ _ mv vw iz zb'
   · rw [h.Qbh lt] at hw
     have wz':w< down i z:=by unfold down; split<;> omega
     exact g.gaps u v w _ uv vw wz' zb' hu hv hw hz
 · rw [h.Qbh (by omega)]; exact g.firstHigh
 · rw [Nat.add_sub_cancel]
   by_cases e:i=b
   · subst i; omega
   have f:=h.Qbx (show i≤ b-1 by omega) (by omega)
   rw [Nat.sub_add_cancel (by omega)] at f
   rw [f]; exact g.lastHigh
def Qki (p:P (b+1)) (B l j:ℕ) :=
 Pinned p B l∧∃ m,Qbz p m∧j+1≤ (slots p (m+1) (b+1)).card
lemma Qqf (lo:l< B) (hi:B≤ b) (h:Qki p B l j) :
 ∃ q,Qd4 q B l j∧Qb3 p q j:=by
 obtain ⟨g,m,pk,hr⟩:=h
 obtain ⟨i,⟨cut,sz⟩,_⟩:=Qiz p _ _ (j+1) hr
 have c:Cut p (m+1) (b+1) i:=by
  rcases cut with eq|c
  · have e:slots p i (b+1)=∅:=by
     apply Finset.eq_empty_of_forall_notMem
     intro t ht
     obtain ⟨_,_,_⟩:=Qm.mp ht
     omega
    simp [e] at sz
  exact c
 obtain ⟨q,a⟩:=Qfy c.2.1.le le_rfl p
 exact ⟨q,⟨a.Qp8 lo hi g pk c,i,Qb3.peak a,a.Qgr.trans sz⟩,m,i,pk,c,a,sz⟩
lemma Qrg (lo:l< B) (hi:B≤ b) (h:Qd4 q B l j) :
 ∃ p,Qki p B l j∧Qb3 p q j:=by
 obtain ⟨g,i,pk,sz⟩:=h
 obtain ⟨p,a⟩:=Qiy (Nat.le_of_lt_succ pk.1) le_rfl (Nat.succ.inj pk.2)
 obtain ⟨mp,c⟩:=a.Qp3 lo hi g
 obtain ⟨m,t⟩:=Qez p
 have eq:=a.Qgr.symm.trans sz
 have sub:=(show Qdl p (m+1) (b+1) i from Or.inr (c m t)).sub
 exact ⟨p,⟨mp,m,t,eq ▸ Finset.card_le_card sub⟩,m,i,t,c m t,a,eq⟩
theorem Qgx (lo:l< B) (hi:B≤ b) (j:ℕ) :
 Nat.card {p:P (b+1) // Qki p B l j} =
 Nat.card {q:P (b+1+1) // Qd4 q B l j}:=by
 apply Qjh (fun p q=>Qb3 p.val q.val j)
 · intro p
   obtain ⟨q,h,a⟩:=Qqf lo hi p.property
   exact ⟨⟨q,h⟩,a⟩
 · intro q
   obtain ⟨p,h,a⟩:=Qrg lo hi q.property
   exact ⟨⟨p,h⟩,a⟩
 · exact fun _ _ _ h g=>Subtype.ext (Qb3.Qku h g)
 · exact fun _ _ _ h g=>Subtype.ext (Qb3.Qkv h g)
lemma Qrw (g:Pinned p B l) (pk:Qbz p j) (s:ℕ) :
 Qki p B l s↔s+1≤ (slots p (j+1) (b+1)).card:=by
 refine ⟨?_,fun e=>⟨g,j,pk,e⟩⟩
 rintro ⟨_,m,t,h⟩
 rwa [Qc6 t pk] at h
lemma Qou (j:ℕ) :
 (Qki p B l j∧Qdi p j)↔Qd4 p B l j:=by
 refine ⟨fun h=>⟨h.1.1,h.2⟩,?_⟩
 rintro ⟨g,r⟩
 obtain ⟨m,t,e⟩:=r
 exact ⟨⟨g,m,t,e.ge⟩,m,t,e⟩
lemma Qpl (j:ℕ) :
 (Qki p B l j∧¬ Qdi p j)↔Qki p B l (j+1):=by
 constructor
 · rintro ⟨⟨g,m,t,e⟩,ne⟩
   have z:(slots p (m+1) (b+1)).card≠j+1:=fun u=>ne ⟨m,t,u⟩
   exact ⟨g,m,t,by omega⟩
 · rintro ⟨g,m,t,e⟩
   refine ⟨⟨g,m,t,by omega⟩,?_⟩
   rintro ⟨r,tr,u⟩
   rw [Qc6 tr t] at u
   omega
def Qc0 (B l c j:ℕ):=Nat.card {p:P (B+c+1) // Qd4 p B l j}
theorem Qqg (lo:l< B) (c j:ℕ) :
 Qc0 B l (c+1) j=Qc0 B l c j+Qc0 B l (c+1) (j+1):=by
 unfold Qc0
 rw [← Nat.add_assoc B c 1,← Qgx lo (Nat.le_add_right B c),
     ← Qgx lo (Nat.le_add_right B c) (j+1),Qea _ (fun p=>Qdi p j)]
 congr 1
 · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _=>Qou j))
 · exact Nat.card_congr (Equiv.subtypeEquivRight (fun _=>Qpl j))
lemma Qqh (h:b< j):Nat.card {p:P (b+1) // Qd4 p B l j}=0:=by
 have:IsEmpty {p:P (b+1) // Qd4 p B l j}:=by
  constructor
  rintro ⟨p,_,m,_,eq⟩
  have:=Qh7 (m:=m) p
  omega
 exact Nat.card_of_isEmpty
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
open SkewSlots (top bot Qdc J)
variable {n b l j:ℕ}
lemma Qq2 {q:P (b+1)} (lo:l≤ 1) (Qz:Qb q b=l) :
 Pinned q b l↔Valid q∧l< Qb q 0∧l< Qb q (b-1):=by
 refine ⟨fun g=>⟨g.good,g.firstHigh,g.lastHigh⟩,?_⟩
 rintro ⟨ok,u,v⟩
 have one:∀ i k,i< k→ k< b+1→ b≤ Qb q i→ b≤ Qb q k→ False:=by
  intro i k ik kb a c
  have:=bound q kb
  have:=bound q (show i< b+1 by omega)
  have:=inj q (show i< b+1 by omega) kb (by omega)
  omega
 refine ⟨⟨Qz,?_⟩,ok,fun i k ik kb a c=>(one i k ik kb a c).elim,?_,u,v⟩
 · intro i k ik kb a c
   have d:=fun e=>inj q (show i< b+1 by omega) (show b< b+1 by omega) e
   have f:=fun e=>inj q (show k< b+1 by omega) (show b< b+1 by omega) e
   have g:=fun e=>inj q (show i< b+1 by omega) (show k< b+1 by omega) e
   by_contra h
   have e:Qb q i≠Qb q b:=fun r=>by have:=d r; omega
   have e':Qb q k≠Qb q b:=fun r=>by have:=f r; omega
   have e'':=g (by omega)
   omega
 · intro i k r s ik kr rs sb a _ c _
   exact (one i r (by omega) (by omega) a c).elim
lemma Qqi (n j:ℕ):Qc0 (n+1) 0 0 j=Qgz n j:=by
 unfold Qgz
 rw [←Qnb]
 apply Nat.card_congr
 refine Equiv.subtypeEquivRight fun p=>?_
 change Qd4 p (n+1) 0 j↔K p 0 j
 constructor
 · rintro ⟨g,h⟩
   have every:∀ i,i< n+1→ 0< Qb p i:=by
    intro i hi
    by_contra! z
    have:=inj p (show i< n+1+1 by omega) (show n+1< n+1+1 by omega)
     (by rw [g.left.Qz]; omega)
    omega
   exact (Qgp (by omega)).mp
    ⟨⟨g.left,g.good,g.asc,g.gaps,fun _ v _ vb _=>every v vb⟩,h⟩
 · intro h
   have g:=((Qgp (by omega)).mpr h).1
   have every:∀ i,i< n+1→ 0< Qb p i:=by
    intro i hi
    by_contra! z
    have:=inj p (show i< n+1+1 by omega) (show n+1< n+1+1 by omega)
     (by rw [g.left.Qz]; omega)
    omega
   exact ⟨⟨g.left,g.good,g.asc,g.gaps,every 0 (by omega),every _ (by omega)⟩,h.Qke⟩
lemma Ins.Ql7 {p:P b} {q:P (b+1)} (h:Ins b 1 p q) (a:ℕ) :
 slots q a b=slots p a b:=by
 ext i
 rw [Qm,Qm]
 unfold Cut
 refine and_congr_right fun _=>and_congr_right fun upper =>
  forall_congr' fun u=>forall_congr' fun w=>imp_congr_right fun _ =>
  imp_congr_right fun ui=>imp_congr_right fun _=>imp_congr_right fun wn=>?_
 rw [h.last wn,h.last (by omega)]
 exact (Qci 1).lt_iff_lt
lemma Ins.Qn1 {p:P (n+1)} {q:P (n+1+1)} (h:Ins (n+1) 1 p q) :
 (slots q ((top p).val+1) (n+1+1)).card=Nat.card (Qdc p):=by
 have z:Qb p (bot p).val=0:=by simp [Qd,bot]
 have low:Qb q (bot p).val=0:=by rw [h.last (bot p).isLt,z]; rfl
 have pos:∀ u,u< n+1→ u≠(bot p).val→ 1< Qb q u:=by
  intro u ub ne
  have d:Qb p u≠0:=fun e=>ne (inj p ub (bot p).isLt (e.trans z.symm))
  rw [h.last ub]; unfold up; split<;> omega
 by_cases e:top p< bot p
 · rw [SkewSlots.Qlt p e,← Qej p,← h.Ql7]
   congr 1
   ext i
   rw [Qm,Qm]
   have gt:(top p).val< (bot p).val:=e
   have lt:=(bot p).isLt
   constructor
   · rintro ⟨a,b,s⟩
     have t:i≤ (bot p).val:=by
      by_contra! f
      have:=s (bot p).val (n+1) gt f (by omega) (by omega)
      omega
     exact ⟨a,by omega,fun u v r w x y=>s u v r w x (by omega)⟩
   · rintro ⟨a,b,s⟩
     have t:i≤ (bot p).val:=by
      by_contra! f
      have:=s (bot p).val i gt f le_rfl b
      omega
     refine ⟨a,by omega,?_⟩
     intro u v r w x y
     by_cases small:v< n+1
     · exact s u v r w x small
     · rw [show v=n+1 by omega,h.fresh]
       exact pos u (by omega) (by omega)
 · rw [SkewSlots.Qlx p (le_of_not_gt e),Qep q (top p).isLt,h.Ql7,Qej]
   intro u m ub
   rw [h.fresh]
   exact pos u ub (by rw [Fin.lt_def] at e; omega)
theorem Qoy (n j:ℕ):Qc0 (n+1+1) 1 0 j=Qgc n j:=by
 symm
 unfold Qgc Qc0 Qd4
 apply Qem le_rfl (by omega) _ _ (fun _ h=>h.1.left.Qz)
 intro p q h
 have pk:=Qh2 p
 have peak:Qbz q (top p).val:=by
  refine ⟨by omega,?_⟩
  rw [h.last pk.1]
  have:=pk.2
  unfold up; split<;> omega
 have rank:Qdi q j↔Nat.card (Qdc p)=j+1:=by
  rw [←h.Qn1]
  refine ⟨?_,fun e=>⟨_,peak,e⟩⟩
  rintro ⟨m,t,s⟩
  rwa [Qc6 t peak] at s
 have e:∀ i,i< n+1+1→ (1< Qb q i↔Qb p i≠0):=by
  intro i hi
  rw [h.last hi]; unfold up; split<;> omega
 rw [Qq2 le_rfl h.fresh,rank,show n+2-1=n+1 by omega,e _ (by omega),e _ (by omega),
  ← h.Qgt (Or.inl le_rfl)]
 unfold Free
 simp only [and_assoc,and_left_comm,and_comm]
end LastCode
end
noncomputable section
namespace LastCode
open PowerSeries SkewRecurrences
def Qd9 (l:ℕ):=if l=0 then Qgz else Qgc
lemma Qj2 (l n j:ℕ) (h:n< j):Qd9 l n j=0:=by
 unfold Qd9
 split
 · have e:=Qdu n j h
   rw [CS,coeff_mk] at e
   exact_mod_cast e
 · obtain ⟨U,r,_⟩:=Qkp
   have t:=Qju Qdu U n j h
   rw [←r,DS,coeff_mk] at t
   exact_mod_cast t
def shifted (l k c j:ℕ) :=
 ∑ t∈Finset.range (k+1),mult c t*Qd9 l k (j+t)
theorem Qm1 (l k c j:ℕ) :
 shifted l k (c+1) j=shifted l k c j+shifted l k (c+1) (j+1):=by
 unfold shifted
 rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun t=>mult c t*Qd9 l k (j+t)),
  Finset.sum_range_succ (fun t=>mult (c+1) t*Qd9 l k (j+1+t))]
 have z:mult (c+1) 0=mult c 0:=by cases c<;> simp [mult]
 rw [Qj2 l k _ (show k< j+1+k by omega),mul_zero,add_zero,add_zero,z,add_right_comm _ _ (∑ t∈Finset.range k,_),
  ← Finset.sum_add_distrib]
 congr 1
 refine Finset.sum_congr rfl fun t _=>?_
 rw [Qjx,add_mul,show j+1+t=j+(t+1) by omega]
lemma Qm0 {l k c j:ℕ} (h:k< j):shifted l k c j=0:=by
 apply Finset.sum_eq_zero
 intro t _
 rw [Qj2 l k _ (show k< j+t by omega),mul_zero]
theorem Qjv (l k c j:ℕ) (lo:l≤ 1) :
 Qc0 (k+1+l) l c j=shifted l k c j:=by
 induction c generalizing j with
 | zero =>
   have a:Qc0 (k+1+l) l 0 j=Qd9 l k j:=by
    rcases show l=0∨l=1 by omega with rfl|rfl
    · exact Qqi k j
    · exact Qoy k j
   rw [a]
   simp [shifted,mult]
 | succ c ih =>
   suffices aux:∀ n r:ℕ,k+1+l+(c+1)< r+n →
    Qc0 (k+1+l) l (c+1) r=shifted l k (c+1) r from
    aux (k+1+l+c+2) j (by omega)
   intro n
   induction n with
   | zero =>
     intro r h
     exact (Qqh (by omega)).trans (Qm0 (by omega)).symm
   | succ n recu =>
     intro r h
     rw [Qqg (show l< k+1+l by omega),Qm1,ih,recu (r+1) (by omega)]
def Qgy (b l c:ℕ):=Nat.card {p:P (b+1) // Pinned p (b+1-c) l}
lemma Qqk (b l:ℕ):Qgy b l 0=Qgy b l 1:=by
 unfold Qgy
 rw [Nat.sub_zero,Nat.add_sub_cancel]
 apply Nat.card_congr
 refine Equiv.subtypeEquivRight fun p=>?_
 have unique:∀ u v,u< v→ v< b+1→ b≤ Qb p u→ b≤ Qb p v→ False:=by
  intro u v uv vb hu hv
  have:=bound p vb
  have:=bound p (show u< b+1 by omega)
  have:=inj p (show u< b+1 by omega) vb (by omega)
  omega
 have make:∀ B,b≤ B→ ∀ t,Pinned p t l→ Pinned p B l:=by
  intro B h t g
  refine ⟨g.left,g.good,?_,?_,g.firstHigh,g.lastHigh⟩
  · intro u v uv vb hu hv
    exact (unique u v uv vb (by omega) (by omega)).elim
  · intro u v w z uv vw wz zb hu _ hw _
    exact (unique u w (by omega) (by omega) (by omega) (by omega)).elim
 exact ⟨make b le_rfl _,make (b+1) (by omega) _⟩
theorem Qik (B l c:ℕ) (lo:l< B) :
 Qgy (B+c) l (c+1)=Qc0 B l (c+1) 0:=by
 unfold Qgy Qc0
 rw [show B+c+1-(c+1)=B by omega,← Nat.add_assoc B c 1,
  ← Qgx lo (Nat.le_add_right B c)]
 refine Nat.card_congr (Equiv.subtypeEquivRight fun p=>⟨fun g=>?_,fun h=>h.1⟩)
 obtain ⟨m,h⟩:=Qez p
 refine ⟨g,m,h,?_⟩
 have a:=Qjw g.left (by omega) h
 have s:(slots p (m+1) (B+c+1)).card≠0 :=
  fun e=>by have:=(Qd0 h.1).mp e; omega
 omega
theorem Qls (l n c:ℕ) (lo:l≤ 1) :
 Qgy (n+1+l+(c-1)) l c =
  ∑ j∈Finset.range (n+1),mult (c-1+1) j*Qd9 l n j:=by
 cases c with
 | zero =>
   rw [Qqk,Qik (n+1+l) l 0 (by omega),Qjv _ _ _ _ lo]
   simp [shifted]
 | succ c =>
   rw [Nat.add_sub_cancel,Qik _ _ _ (by omega),Qjv _ _ _ _ lo]
   simp [shifted]
end LastCode
end
namespace LastCode
open SkewGluing
variable {b s t k B d l j:ℕ} {x x':P (d+1)} {y:P (t+1)} {z:P (b+1)}
theorem Qp0 (f:ℕ→ ℕ) (sd:s≤ d+1)
 (bd:∀ i,i< s→ f i≤ d)
 (injf:∀ i j,i< s→ j< s→ f i=f j→ i=j) :
 ∃ x:P (d+1),Qfb x s∧∀ i,i< s→ Qb x i=f i:=by
 let U:=(Finset.range s).image f
 let V:=Finset.range (d+1) \ U
 have sub:U⊆Finset.range (d+1):=by
  intro i hi
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bd j (Finset.mem_range.mp hj)))
 have cu:U.card=s:=by
  refine (Finset.card_image_iff.mpr ?_).trans (Finset.card_range _)
  exact fun i hi j hj e=>injf _ _ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
 have cv:V.card=d+1-s:=by
  unfold V
  rw [Finset.card_sdiff_of_subset sub,Finset.card_range,cu]
 let e:=V.orderEmbOfFin cv
 let g:=fun i:ℕ=>if h:s≤ i∧i≤ d then e ⟨i-s,by omega⟩ else f i
 have back:∀ i,s≤ i→ i≤ d→ g i∈V:=by
  intro i si ib
  unfold g; rw [dif_pos ⟨si,ib⟩]; exact V.orderEmbOfFin_mem cv _
 have ord:∀ i j,s≤ i→ i< j→ j≤ d→ g i< g j:=by
  intro i j si ij jd
  unfold g
  rw [dif_pos (show s≤ i∧i≤ d by omega),dif_pos (show s≤ j∧j≤ d by omega)]
  apply e.strictMono
  simp only [Fin.lt_def]; omega
 have front:∀ i,i< s→ g i=f i:=fun i hi=>dif_neg (by omega)
 have hb:∀ i,i< d+1→ g i< d+1:=by
  intro i hi
  rcases lt_or_ge i s with h|h
  · rw [front i h]; exact Nat.lt_succ_of_le (bd _ h)
  exact Finset.mem_range.mp (Finset.mem_sdiff.mp (back i h (by omega))).1
 have neq:∀ i j,i< j→ j< d+1→ g i≠g j:=by
  intro i j ij jb eq
  by_cases si:s≤ i
  · exact (ord i j si ij (by omega)).ne eq
  rw [front i (by omega)] at eq
  by_cases sj:s≤ j
  · exact (Finset.mem_sdiff.mp (back j sj (by omega))).2
     (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),eq⟩)
  rw [front j (by omega)] at eq
  exact ij.ne (injf i j (by omega) (by omega) eq)
 obtain ⟨y,hy⟩:=realize g hb (by
  intro i j hi hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (neq i j h hj eq)
  · exact h
  · exact False.elim (neq j i h hi eq.symm))
 refine ⟨y,?_,fun i hi=>(hy i (by omega)).trans (front i hi)⟩
 intro i j si ij jd
 rw [hy i (by omega),hy j (by omega)]
 exact ord _ _ si ij jd
structure Dim (b d t s B k:ℕ):Prop where
 size:b=B+d
 split:b=s+1+t
 small:s≤ d
 ks:k< s
 pos:0< B
structure Head (x:P (d+1)) (s k:ℕ):Prop where
 endval:Qb x s=k
 anchor:∃ i,i< s∧Qb x i=k+1
 large:∀ i,s< i→ i≤ d→ k+1< Qb x i
 sorted:Qfb x (s+1)
structure Front (z:P (b+1)) (s k B:ℕ):Prop where
 endval:Qb z s=k
 anchor:∃ i,i< s∧Qb z i=k+1+B
 band:∀ i,i≤ s→ Qb z i≤ k∨k+1+B≤ Qb z i
 allLow:∀ i,i≤ b→ Qb z i≤ k→ i≤ s
def push (k B v:ℕ):=if v≤ k then v else v+B
lemma Qd7 (k B:ℕ):StrictMono (push k B):=by
 intro u v h; unfold push; split<;> split<;> omega
def Qca (x:P (d+1)) (s k B v:ℕ) :=
 if v< B then k+1+v else Qb x (s+1+(v-B))+B
structure Link (z:P (b+1)) (x:P (d+1)) (y:P (t+1)) (s k B:ℕ):Prop where
 dim:Dim b d t s B k
 hd:Head x s k
 pre:∀ i,i≤ s→ Qb z i=push k B (Qb x i)
 post:∀ i,i≤ t→ Qb z (s+1+i)=Qca x s k B (Qb y i)
lemma Dim.idx (a:Dim b d t s B k) {v:ℕ} (bv:B≤ v) (vt:v≤ t) :
 s+1+(v-B)≤ d:=by have:=a.size; have:=a.split; omega
lemma Dim.high (a:Dim b d t s B k) (h:Head x s k) {v:ℕ} (bv:B≤ v) (vt:v≤ t) :
 k+1+B< Qca x s k B v:=by
 have:=h.large _ (by omega) (a.idx bv vt)
 rw [Qca,if_neg (by omega)]; omega
lemma Dim.mon (a:Dim b d t s B k) (h:Head x s k) {u v:ℕ} (uv:u< v) (vt:v≤ t) :
 Qca x s k B u< Qca x s k B v:=by
 by_cases bv:v< B
 · simp only [Qca,if_pos bv,if_pos (show u< B by omega)]; omega
 by_cases bu:u< B
 · have:=a.high h (not_lt.mp bv) vt
   rw [show Qca x s k B u=k+1+u from if_pos bu]; omega
 have:=h.sorted (s+1+(u-B)) (s+1+(v-B)) (by omega) (by omega) (a.idx (not_lt.mp bv) vt)
 simp only [Qca,if_neg bu,if_neg bv]; omega
lemma Dim.unique (a:Dim b d t s B k) (h:Head x s k) {u v:ℕ} (ut:u≤ t) (vt:v≤ t)
 (e:Qca x s k B u=Qca x s k B v):u=v:=by
 rcases lt_trichotomy u v with lt|lt|lt
 · exact False.elim ((a.mon h lt vt).ne e)
 · exact lt
 · exact False.elim ((a.mon h lt ut).ne e.symm)
lemma Dim.disjoint (a:Dim b d t s B k) (h:Head x s k) {i v:ℕ} (is':i≤ s)
 (vt:v≤ t):push k B (Qb x i)≠Qca x s k B v:=by
 have:=a.small
 by_cases lt:v< B
 · rw [Qca,if_pos lt]; unfold push; split<;> omega
 have hd:=a.idx (not_lt.mp lt) vt
 have big:=h.large _ (by omega) hd
 have ne:Qb x i≠Qb x (s+1+(v-B)) :=
  fun e=>by have:=inj x (show i< d+1 by omega) (by omega) e; omega
 rw [Qca,if_neg lt]; unfold push; split<;> omega
theorem Qps (a:Dim b d t s B k) (h:Head x s k) (y:P (t+1)) :
 ∃ z:P (b+1),Link z x y s k B:=by
 have:=a.size
 have:=a.small
 have:=a.split
 let g:=fun i=>if i≤ s then push k B (Qb x i) else Qca x s k B (Qb y (i-(s+1)))
 have bd:∀ i,i< b+1→ g i< b+1:=by
  intro i ib
  unfold g; split
  · have:=bound x (show i< d+1 by omega)
    unfold push; split<;> omega
  · have:=bound y (show i-(s+1)<t+1 by omega)
    unfold Qca; split
    · have:=a.ks; omega
    · rename_i e
      have:=bound x (Nat.lt_succ_of_le (a.idx (not_lt.mp e) (by omega))); omega
 obtain ⟨p,hp⟩:=realize g bd (by
  intro i j ib jb e
  have v:∀ u,s< u→ u≤ b→ Qb y (u-(s+1))≤ t :=
   fun u _ _=>Nat.le_of_lt_succ (bound y (by omega))
  unfold g at e
  split at e<;> split at e
  · exact inj x (by omega) (by omega) ((Qd7 k B).injective e)
  · exact False.elim (a.disjoint h (by omega) (v j (by omega) (by omega)) e)
  · exact False.elim (a.disjoint h (by omega) (v i (by omega) (by omega)) e.symm)
  · have:=inj y (by omega) (by omega) (a.unique h (v i (by omega) (by omega))
     (v j (by omega) (by omega)) e)
    omega)
 refine ⟨p,a,h,fun i hi=>(hp i (by omega)).trans (if_pos hi),?_⟩
 intro i hi
 rw [hp _ (by omega)]
 simp only [g,if_neg (show ¬s+1+i≤ s by omega),Nat.add_sub_cancel_left]
theorem Qpr (a:Dim b d t s B k) (r:Front z s k B) :
 ∃ (x:P (d+1)) (y:P (t+1)),Link z x y s k B:=by
 have:=a.size
 have:=a.split
 have:=a.small
 let f:=fun i=>if Qb z i≤ k then Qb z i else Qb z i-B
 have pre:∀ i,i≤ s→ Qb z i=push k B (f i):=by
  intro i hi
  have:=r.band i hi
  unfold push f; split_ifs<;> omega
 obtain ⟨x,sort,px⟩:=Qp0 (d:=d) (s:=s+1) f (by omega) (by
  intro i hi
  have:=bound z (show i< b+1 by omega)
  have:=a.ks
  unfold f; split<;> omega) (by
  intro i j hi hj eq
  exact inj z (by omega) (by omega) (by rw [pre i (by omega),pre j (by omega),eq]))
 have pr:∀ i,i≤ s→ Qb z i=push k B (Qb x i):=by
  intro i hi; rw [px i (by omega)]; exact pre i hi
 obtain ⟨u,us,hu⟩:=r.anchor
 have anchor:Qb x u=k+1:=(Qd7 k B).injective
  ((pr u us.le).symm.trans (hu.trans (if_neg (by omega):push k B (k+1)=_).symm))
 have hd:Head x s k:=by
  refine ⟨by rw [px s (by omega)]; simp [f,r.endval],⟨u,us,anchor⟩,?_,sort⟩
  intro i si id
  by_contra! e
  by_cases h:Qb x i=k+1
  · have:=inj x (show i<d+1 by omega) (show u<d+1 by omega) (h.trans anchor.symm); omega
  have:=a.ks
  obtain ⟨j,jb,eq⟩:=Qew z (show Qb x i< b+1 by omega)
  have js:=r.allLow j (by omega) (by omega)
  have ne:=inj x (show i<d+1 by omega) (show j<d+1 by omega)
   (by rw [px j (by omega)]; unfold f; rw [eq,if_pos (by omega)])
  omega
 have find:∀ i,i< t+1→ ∃ v,v≤ t∧Qca x s k B v=Qb z (s+1+i):=by
  intro i hi
  let w:=Qb z (s+1+i)
  have wb:w≤ b:=Nat.le_of_lt_succ (bound z (by omega))
  have wk:k< w:=by
   by_contra! e; have:=r.allLow _ (by omega) e; omega
  by_cases lt:w< k+1+B
  · refine ⟨w-(k+1),by omega,?_⟩
    rw [Qca,if_pos (by omega)]; change _=w; omega
  obtain ⟨j,jd,eq⟩:=Qew x (show w-B< d+1 by omega)
  have sj:s< j:=by
   by_contra! js
   have e:=pr j js
   rw [eq,push,if_neg (by omega)] at e
   have:=inj z (show j< b+1 by omega) (show s+1+i< b+1 by omega)
    (show Qb z j=w by omega)
   omega
  refine ⟨B+(j-(s+1)),by omega,?_⟩
  rw [Qca,if_neg (by omega),Nat.add_sub_cancel_left,Nat.add_sub_of_le sj,eq]
  change _=w; omega
 let g:=fun i=>if hi:i< t+1 then (find i hi).choose else 0
 have spec:∀ i,i< t+1→ g i≤ t∧Qca x s k B (g i)=Qb z (s+1+i):=by
  intro i hi; simp only [g,dif_pos hi]; exact (find i hi).choose_spec
 obtain ⟨y,hy⟩:=realize g (n:=t+1) (fun i hi=>Nat.lt_succ_of_le (spec i hi).1) (by
  intro i j hi hj e
  have:=inj z (show s+1+i<b+1 by omega) (show s+1+j<b+1 by omega)
   (by rw [←(spec i hi).2,← (spec j hj).2,e])
  omega)
 refine ⟨x,y,a,hd,pr,?_⟩
 intro i hi; rw [hy i (by omega),(spec i (by omega)).2]
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l:ℕ} {x:P (d+1)} {y:P (t+1)} {z:P (b+1)}
lemma Link.front (w:Link z x y s k B):Front z s k B:=by
 obtain ⟨a,h,e⟩:=w.hd.anchor
 have:=w.dim.split
 refine ⟨by rw [w.pre s le_rfl,w.hd.endval]; simp [push],
  ⟨a,h,by rw [w.pre _ h.le,e,push,if_neg (by omega)]⟩,?_,?_⟩
 · intro i hi; rw [w.pre i hi,push]; split<;> omega
 intro i ib low
 by_contra! gt
 obtain ⟨u,ut,rfl⟩:∃ u,u≤ t∧i=s+1+u:=⟨i-(s+1),by omega,by omega⟩
 rw [w.post u ut] at low
 by_cases g:Qb y u< B
 · rw [Qca,if_pos g] at low; omega
 have:=w.dim.high w.hd (not_lt.mp g) (Nat.le_of_lt_succ (bound y (by omega)))
 omega
lemma Link.factors (w:Link z x y s k B) {x':P (d+1)} {y':P (t+1)}
 (w':Link z x' y' s k B):x=x'∧y=y':=by
 have eq:x=x':=by
  apply Qij w.hd.sorted w'.hd.sorted
  intro i hi
  exact (Qd7 k B).injective ((w.pre i (by omega)).symm.trans (w'.pre i (by omega)))
 subst x'
 refine ⟨rfl,Qg6 ?_⟩
 intro i hi
 exact w.dim.unique w.hd (Nat.le_of_lt_succ (bound y hi)) (Nat.le_of_lt_succ (bound y' hi))
  ((w.post i (by omega)).symm.trans (w'.post i (by omega)))
lemma Link.unique (w:Link z x y s k B) {z':P (b+1)} (w':Link z' x y s k B):z=z':=by
 have:=w.dim.split
 apply Qg6
 intro i ib
 by_cases a:i≤ s
 · rw [w.pre i a,w'.pre i a]
 obtain ⟨r,h,rfl⟩:∃ r,r≤ t∧i=s+1+r:=⟨i-(s+1),by omega,by omega⟩
 rw [w.post r h,w'.post r h]
lemma Link.rel (w:Link z x y s k B) {i j:ℕ} (it:i≤ t) (jt:j≤ t) :
 Qb z (s+1+i)< Qb z (s+1+j)↔Qb y i< Qb y j:=by
 rw [w.post i it,w.post j jt]
 have u:=Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le it))
 have v:=Nat.le_of_lt_succ (bound y (Nat.lt_succ_of_le jt))
 refine ⟨fun lt=>?_,fun a=>w.dim.mon w.hd a v⟩
 rcases lt_trichotomy (Qb y i) (Qb y j) with h|h|h
 · exact h
 · rw [h] at lt; exact False.elim (lt_irrefl _ lt)
 · exact False.elim (lt_asymm lt (w.dim.mon w.hd h u))
lemma Link.mark (w:Link z x y s k B) {i:ℕ} (it:i≤ t) :
 k+1+B< Qb z (s+1+i)↔B≤ Qb y i:=by
 rw [w.post i it]
 by_cases h:B≤ Qb y i
 · exact iff_of_true (w.dim.high w.hd h (Nat.le_of_lt_succ (bound y (by omega)))) h
 rw [Qca,if_pos (by omega)]; omega
lemma Link.tail_tests (w:Link z x y s k B) (S:Fin (b+1)) (hs:S.val=s) :
 (Clean (values z) (Tail S)↔Valid y) ∧
 (Qfp (values z) (Tail S) (k+1+B)↔Qje y B) ∧
 (Qc7 (values z) (Tail S) (k+1+B)↔Qkl y B):=by
 have split:=w.dim.split
 let f:Fin (t+1)→ Fin (b+1):=fun i=>⟨s+1+i.val,by omega⟩
 have mono:StrictMono f:=by
  intro i j h
  simp only [f,Fin.lt_def]; omega
 have mem:∀ i,Tail S i↔∃ j,f j=i:=by
  intro i
  unfold Tail
  constructor
  · intro si
    exact ⟨⟨i.val-(s+1),by omega⟩,Fin.ext (show s+1+(i.val-(s+1))=i.val by omega)⟩
  · rintro ⟨j,rfl⟩; simp only [f,Fin.lt_def]; omega
 have rel:∀ i j,values z (f i)< values z (f j)↔Qb y i.val< Qb y j.val:=by
  intro i j
  unfold values
  rw [←Qd z,← Qd z]
  exact w.rel (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
 have mark:∀ i,k+1+B< values z (f i)↔B≤ Qb y i.val:=by
  intro i
  unfold values
  rw [←Qd z]; exact w.mark (Nat.le_of_lt_succ i.isLt)
 have low:∀ i,values z (f i)≤ k+1+B↔Qb y i.val< B:=by
  intro i; rw [←not_lt,mark,not_le]
 have sel:Selection z (Tail S) y (OrderEmbedding.ofStrictMono f mono):=by
  refine ⟨mem,fun i j=>?_⟩
  have:=rel i j
  rw [Qd,Qd] at this
  exact this.symm
 refine ⟨sel.clean.symm,⟨?_,?_⟩,⟨?_,?_⟩⟩
 · intro a i j ij jt hi hj
   let u:Fin (t+1):=⟨i,by omega⟩
   let v:Fin (t+1):=⟨j,jt⟩
   exact (rel u v).mp (a _ _ ((mem _).mpr ⟨u,rfl⟩) ((mem _).mpr ⟨v,rfl⟩)
    (mono (show u< v from ij)) ((mark u).mpr hi) ((mark v).mpr hj))
 · intro a i j ti tj ij hi hj
   obtain ⟨u,rfl⟩:=(mem i).mp ti
   obtain ⟨v,rfl⟩:=(mem j).mp tj
   exact (rel u v).mpr (a _ _ (mono.lt_iff_lt.mp ij) v.isLt
    ((mark u).mp hi) ((mark v).mp hj))
 · intro a i j k r ij jk kr rt hi hj hk hr
   let I:Fin (t+1):=⟨i,by omega⟩
   let J:Fin (t+1):=⟨j,by omega⟩
   let K:Fin (t+1):=⟨k,by omega⟩
   let R:Fin (t+1):=⟨r,rt⟩
   exact (rel R J).mp (a _ _ _ _ ((mem _).mpr ⟨I,rfl⟩) ((mem _).mpr ⟨J,rfl⟩)
    ((mem _).mpr ⟨K,rfl⟩) ((mem _).mpr ⟨R,rfl⟩) (mono (show I< J from ij))
    (mono (show J< K from jk)) (mono (show K< R from kr))
    ((mark I).mpr hi) ((low J).mpr hj) ((mark K).mpr hk) ((low R).mpr hr))
 · intro a i j k r ti tj tk tr ij jk kr hi hj hk hr
   obtain ⟨I,rfl⟩:=(mem i).mp ti
   obtain ⟨J,rfl⟩:=(mem j).mp tj
   obtain ⟨K,rfl⟩:=(mem k).mp tk
   obtain ⟨R,rfl⟩:=(mem r).mp tr
   exact (rel R J).mpr (a _ _ _ _ (mono.lt_iff_lt.mp ij) (mono.lt_iff_lt.mp jk)
    (mono.lt_iff_lt.mp kr) R.isLt ((mark I).mp hi) ((low J).mp hj)
    ((mark K).mp hk) ((low R).mp hr))
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l:ℕ} {x:P (d+1)} {y:P (t+1)} {z:P (b+1)}
def Qd2 (k B l v:ℕ):=if v≤ k then v else if v=k+1 then k+1+l else v+(B-1)
lemma lift_mono (lo:l< B) (k:ℕ):StrictMono (Qd2 k B l):=by
 intro u v uv
 unfold Qd2; split_ifs<;> omega
lemma Qq4 (lo:l< B) (k v:ℕ):Qd2 k B l (up (k+1) v)=push k B v:=by
 unfold Qd2 up push; split_ifs<;> omega
def Qkk (x:P (d+1)) (k:ℕ):=∃ q,Ins (d+1) (k+1) x q∧Valid q
set_option maxHeartbeats 1200000 in
lemma Link.Qrc (w:Link z x y s k B) (lo:l< B) (Qz:Qb z b=k+1+l)
 {H S:Fin (b+1)} (anchor:values z H=k+1+B) (sp:S.val=s)
 (rise:Qfp (values z) (Tail S) (k+1+B)) :
 Clean (values z) (Skeleton (values z) H S (Fin.last b))↔Qkk x k:=by
 obtain ⟨sz,spl,sd,ks,_⟩:=w.dim
 obtain ⟨q,a⟩:=Qfy le_rfl (show k+1≤ d+1 by omega) x
 have bd:∀ i:Fin (d+1+1),Qd2 k B l (q i).val< b+1:=by
  intro i; unfold Qd2; split_ifs<;> omega
 let f:Fin (d+1+1)→ Fin (b+1):=fun i=>z.symm ⟨_,bd i⟩
 have val:∀ i,values z (f i)=Qd2 k B l (q i).val:=by
  intro i; simp [f,values]
 have old:∀ i:Fin (d+1+1),i.val≤ d→ values z (f i)=push k B (Qb x i.val):=by
  intro i h
  rw [val,← Qd,a.last (by omega),Qq4 lo]
 have last:∀ i:Fin (d+1+1),i.val=d+1→ (f i).val=b:=by
  intro i h
  have e:=val i
  unfold values at e
  rw [←Qd z,← Qd q,h,a.fresh,Qd2,if_neg (by omega),if_pos rfl] at e
  exact inj z (f i).isLt (by omega) (e.trans Qz.symm)
 have pre:∀ i:Fin (d+1+1),i.val≤ s→ (f i).val=i.val:=by
  intro i h
  have e:=old i (by omega)
  unfold values at e; rw [←Qd] at e
  exact inj z (f i).isLt (by omega) (e.trans (w.pre _ h).symm)
 have big:∀ i:Fin (d+1+1),s< i.val→ i.val≤ d→ k+1+B< values z (f i):=by
  intro i h e
  have:=w.hd.large i.val h e
  rw [old i e,push,if_neg (by omega)]; omega
 have past:∀ i:Fin (d+1+1),s< i.val→ i.val≤ d→ Tail S (f i):=by
  intro i h e
  unfold Tail
  by_contra! g
  have u:=old i e; unfold values at u
  rw [←Qd,w.pre _ (by omega)] at u
  have:=inj x (show (f i).val< d+1 by omega) (by omega) ((Qd7 k B).injective u)
  omega
 have mono:StrictMono f:=by
  intro i j ij
  have ne:f i≠f j:=by
   intro e
   have r:=val i; rw [e,val] at r
   exact ij.ne (q.injective (Fin.ext ((lift_mono lo k).injective r.symm)))
  by_cases e:j.val=d+1
  · have:=last j e; omega
  have jd:j.val≤ d:=by omega
  by_cases u:j.val≤ s
  · have:=pre i (by omega); have:=pre j u; omega
  have tj:=past j (by omega) jd
  by_cases h:i.val≤ s
  · have:=pre i h; unfold Tail at tj; omega
  have ti:=past i (by omega) (by omega)
  by_contra! bad
  have r:=rise _ _ tj ti (lt_of_le_of_ne bad (Ne.symm ne))
   (big j (by omega) jd) (big i (by omega) (by omega))
  rw [old _ jd,old _ (by omega)] at r
  exact (not_lt.mpr (w.hd.sorted _ _ (by omega) ij jd).le) ((Qd7 k B).lt_iff_lt.mp r)
 have sel:Selection z (Skeleton (values z) H S (Fin.last b)) q (OrderEmbedding.ofStrictMono f mono):=by
  constructor
  · intro i
    change Skeleton (values z) H S (Fin.last b) i↔∃ j,f j=i
    constructor
    · rintro (h|h|h)
      · let j:Fin (d+1+1):=⟨i.val,by omega⟩
        exact ⟨j,Fin.ext (pre j (show i.val≤ s by omega))⟩
      · rw [anchor] at h
        unfold values at h
        let r:Fin (d+1+1):=⟨(z i).val-(B-1),by omega⟩
        refine ⟨q.symm r,z.injective (Fin.ext ?_)⟩
        change values z (f (q.symm r))=(z i).val
        rw [val,Equiv.apply_symm_apply]
        simp only [Qd2,r]; split_ifs<;> omega
      · exact ⟨Fin.last _,Fin.ext (by rw [last _ rfl,h]; rfl)⟩
    · rintro ⟨i,rfl⟩
      by_cases h:i.val≤ s
      · exact Or.inl (by have:=pre i h; omega)
      by_cases e:i.val≤ d
      · exact Or.inr (Or.inl (by rw [anchor]; exact big _ (by omega) e))
      exact Or.inr (Or.inr (Fin.ext (last i (by omega))))
  · intro i j
    change (q i).val< (q j).val↔values z (f i)< values z (f j)
    rw [val,val,(lift_mono lo k).lt_iff_lt]
 rw [←sel.clean]
 exact ⟨fun h=>⟨q,a,h⟩,fun ⟨r,u,v⟩=>by rw [a.unique u]; exact v⟩
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l w:ℕ} {x:P (d+1)} {y:P (t+1)} {z:P (b+1)}
def Qry (z:P (b+1)) (w:ℕ):=∀ i j,i< j→ j< w→ Qb z i< Qb z j
structure Shape (z:P (b+1)) (L w:ℕ):Prop where
 Qz:Qb z b=L
 ord:LowInc z b L
 Qb7:∀ i,i< b→ Qb z i< L→ L≤ Qb z (i+1)
 fst:L< Qb z 0
 lst:L< Qb z (b-1)
 len:w≤ b+1
 run:Qry z w
structure Start (x:P (d+1)) (s k w:ℕ):Prop where
 ord:LowInc x (s+1) k
 Qb7:∀ i,i< s→ Qb x i< k→ k< Qb x (i+1)
 fst:k< Qb x 0
 len:w≤ s
 run:Qry x w
structure Ends (y:P (t+1)) (l:ℕ):Prop where
 Qz:Qb y t=l
 fst:l< Qb y 0
 lst:l< Qb y (t-1)
lemma Link.Qd8 (a:Link z x y s k B) (lo:l< B) {i:ℕ} (hi:i≤ s) :
 (Qb z i< k+1+l↔Qb x i≤ k)∧(k+1+l< Qb z i↔k< Qb x i):=by
 rw [a.pre _ hi,push]; split<;> omega
lemma Link.Qhu (a:Link z x y s k B) {i j:ℕ} (hi:i≤ s) (hj:j≤ s) :
 Qb z i< Qb z j↔Qb x i< Qb x j:=by
 rw [a.pre i hi,a.pre j hj,(Qd7 k B).lt_iff_lt]
lemma Link.Qka (a:Link z x y s k B) (lo:l< B) {i:ℕ} (hi:i≤ t) :
 (Qb z (s+1+i)=k+1+l↔Qb y i=l)∧(k+1+l< Qb z (s+1+i)↔l< Qb y i):=by
 rw [a.post _ hi]
 by_cases lt:Qb y i< B
 · rw [Qca,if_pos lt]; omega
 have:=a.dim.high a.hd (not_lt.mp lt) (Nat.le_of_lt_succ (bound y (by omega)))
 omega
lemma Link.order (a:Link z x y s k B) (lo:l< B) (small:l≤ 1)
 (Qz:Qb z b=k+1+l) (ord:LowInc x (s+1) k):LowInc z b (k+1+l):=by
 have:=a.dim.split
 intro i j ij jb il jl
 have ne:∀ u,u< b→ Qb z u≠k+1+l:=fun u ub e =>
  ub.ne (inj z (by omega) (by omega) (e.trans Qz.symm))
 by_cases pre:j≤ s
 · exact (a.Qhu (by omega) pre).mpr (ord i j ij (by omega)
    ((a.Qd8 lo (by omega)).1.mp (lt_of_le_of_ne il (ne i (by omega))))
    ((a.Qd8 lo pre).1.mp (lt_of_le_of_ne jl (ne j jb))))
 have high:∀ u,u≤ b→ s< u→ k< Qb z u :=
  fun u ub su=>lt_of_not_ge fun e=>su.not_ge (a.front.allLow u ub e)
 have:=high j jb.le (by omega)
 by_cases u:i≤ s
 · have:=a.front.band i u; omega
 have:=high i (by omega) (by omega)
 have:=ne i (by omega)
 have:=ne j jb
 have neq:Qb z i≠Qb z j:=fun e=>ij.ne (inj z (by omega) (by omega) e)
 omega
lemma Link.shape (a:Link z x y s k B) (lo:l< B) (small:l≤ 1) (tp:0< t) :
 Shape z (k+1+l) w↔Start x s k w∧Ends y l:=by
 obtain ⟨_,spl,_,ks,_⟩:=a.dim
 have fst:=(a.Qka lo (Nat.zero_le t)).2
 rw [Nat.add_zero] at fst
 have lst:=(a.Qka lo (Nat.sub_le t 1)).2
 rw [show s+1+(t-1)=b-1 by omega] at lst
 have Qz:=(a.Qka lo (le_refl t)).1
 rw [←spl] at Qz
 constructor
 · intro h
   have Qb7:∀ i,i< s→ Qb x i< k→ k< Qb x (i+1):=by
    intro i is' low
    have r:=h.Qb7 i (by omega) ((a.Qd8 lo is'.le).1.mpr low.le)
    have:=(a.Qd8 lo (show i+1≤ s by omega)).1
    omega
   have prv:k< Qb x (s-1):=by
    by_contra! le
    have ne:Qb x (s-1)≠k:=fun e =>
     (show s-1≠s by omega) (inj x (by have:=a.dim.small; omega)
       (by have:=a.dim.small; omega) (e.trans a.hd.endval.symm))
    have:=Qb7 (s-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega),a.hd.endval] at this
    omega
   have len:w≤ s:=by
    by_contra! lt
    have e:=(a.Qhu (Nat.sub_le s 1) le_rfl).mp (h.run (s-1) s (by omega) lt)
    rw [a.hd.endval] at e; omega
   refine ⟨⟨?_,Qb7,(a.Qd8 lo (Nat.zero_le _)).2.mp h.fst,len,?_⟩,
    ⟨Qz.mp h.Qz,fst.mp (h.Qb7 s (by omega) (by rw [a.front.endval]; omega)|>.lt_of_ne
      (fun eq=>(show s+1≠b by omega) (inj z (by omega) (by omega) (eq.symm.trans h.Qz.symm)))),
      lst.mp h.lst⟩⟩
   · intro i j ij jb u v
     exact (a.Qhu (by omega) (by omega)).mp (h.ord _ _ ij (by omega)
      ((a.Qd8 lo (by omega)).1.mpr u).le ((a.Qd8 lo (by omega)).1.mpr v).le)
   · intro i j ij jb; exact (a.Qhu (by omega) (by omega)).mp (h.run i j ij jb)
 · rintro ⟨h,g⟩
   have tt:=Qz.mpr g.Qz
   have len:=h.len
   have o:=a.order lo small tt h.ord
   refine ⟨tt,o,?_,(a.Qd8 lo (Nat.zero_le _)).2.mpr h.fst,lst.mpr g.lst,by omega,?_⟩
   · intro i ib low
     rcases lt_trichotomy i s with lt|eq|gt
     · have e:=(a.Qd8 lo lt.le).1.mp low
       have ne:Qb x i≠k:=fun e=>lt.ne (inj x (by have:=a.dim.small; omega)
        (by have:=a.dim.small; omega) (e.trans a.hd.endval.symm))
       exact ((a.Qd8 lo (by omega)).2.mpr (h.Qb7 i lt (by omega))).le
     · subst i; exact (fst.mpr g.fst).le
     have big:k< Qb z i:=lt_of_not_ge fun e=>gt.not_ge (a.front.allLow i ib.le e)
     by_contra! bad
     by_cases e:i+1=b
     · rw [e,tt] at bad; omega
     have:=o i (i+1) (by omega) (by omega) low.le bad.le
     omega
   · intro i j ij jb; exact (a.Qhu (by omega) (by omega)).mpr (h.run i j ij jb)
end LastCode
namespace LastCode
open SkewGluing
variable {b s t k B d l w:ℕ} {x:P (d+1)} {y:P (t+1)} {z:P (b+1)}
def Qe3 (z:P (b+1)) (L w:ℕ):=Valid z∧Shape z L w
def Qmh (x:P (d+1)) (s k w:ℕ):=Head x s k∧Start x s k w∧Qkk x k
lemma Link.good (a:Link z x y s k B) (lo:l< B) (g:Shape z (k+1+l) w) :
 Valid z↔Qkk x k∧Qje y B∧Qkl y B∧Valid y:=by
 obtain ⟨r,rs,h⟩:=a.front.anchor
 have:=a.dim.split
 let H:Fin (b+1):=⟨r,by omega⟩
 let S:Fin (b+1):=⟨s,by omega⟩
 let Z:Fin (b+1):=Fin.last b
 have anchor:values z H=k+1+B:=(Qd z H).symm.trans h
 have pivot:values z S=k:=(Qd z S).symm.trans a.front.endval
 have Qz:values z Z=k+1+l:=(Qd z Z).symm.trans g.Qz
 have f:Frame (values z) H S Z:=by
  refine ⟨fun _ _ e=>z.injective (Fin.ext e),fun i=>Fin.le_last i,rs,
   show s< b by omega,by rw [pivot,Qz]; omega,by rw [Qz,anchor]; omega,?_,?_⟩
  · intro i is' gt
    rw [anchor]
    have e:=a.front.band i.val is'
    rw [Qd] at e
    rw [Qz] at gt; unfold values at *; omega
  · intro i j ij il jl
    rw [Qz] at il jl
    unfold values at *
    rw [←Qd z i,← Qd z j] at *
    rcases (Fin.le_last j).lt_or_eq with jb|jb
    · exact g.ord _ _ ij jb il jl
    subst j
    rw [Fin.val_last,g.Qz]
    exact lt_of_le_of_ne il (fun e=>ij.ne (z.injective (Fin.ext
     ((Qd z i).symm.trans (e.trans Qz.symm)))))
 obtain ⟨cl,ri,se⟩:=a.tail_tests S rfl
 rw [←anchor] at ri se
 rw [Valid,Qde,Qi1 f]
 constructor
 · rintro ⟨sk,sep,sm⟩
   have rise:=f.Qix sk
   exact ⟨(a.Qrc lo g.Qz anchor rfl (by rw [←anchor]; exact rise)).mp sk,
    ri.mp rise,se.mp sep,cl.mp ((collapse rise sep).mpr sm)⟩
 · rintro ⟨co,inc,Qb7,v⟩
   have rise:=ri.mpr inc
   exact ⟨(a.Qrc lo g.Qz anchor rfl (by rw [←anchor]; exact rise)).mpr co,
    se.mpr Qb7,(collapse rise (se.mpr Qb7)).mp (cl.mpr v)⟩
lemma Link.Qrm (a:Link z x y s k B) (lo:l< B) (small:l≤ 1) (tp:0< t) :
 Qe3 z (k+1+l) w↔Qmh x s k w∧Pinned y B l:=by
 constructor
 · rintro ⟨v,h⟩
   obtain ⟨pr,g⟩:=(a.shape lo small tp).mp h
   obtain ⟨co,asc,Qb7,vy⟩:=(a.good lo h).mp v
   refine ⟨⟨a.hd,pr,co⟩,⟨⟨g.Qz,?_⟩,vy,asc,Qb7,g.fst,g.lst⟩⟩
   intro i j ij jt il jl
   have n1:Qb y i≠l:=fun e=>(show i≠t by omega)
    (inj y (by omega) (by omega) (e.trans g.Qz.symm))
   have n2:Qb y j≠l:=fun e=>jt.ne
    (inj y (by omega) (by omega) (e.trans g.Qz.symm))
   have:=inj y (show i< t+1 by omega) (show j< t+1 by omega)
    (by omega:Qb y i=Qb y j)
   omega
 · rintro ⟨⟨_,pr,co⟩,g⟩
   have h:=(a.shape lo small tp).mpr ⟨pr,g.left.Qz,g.firstHigh,g.lastHigh⟩
   exact ⟨(a.good lo h).mpr ⟨co,g.asc,g.gaps,g.good⟩,h⟩
noncomputable def Qni (d s k w:ℕ):=Nat.card {x:P (d+1) // Qmh x s k w}
theorem Qn8 (a:Dim b d t s B k) (lo:l< B) (small:l≤ 1) (tp:0< t) (w:ℕ) :
 Nat.card {z:P (b+1) // Qe3 z (k+1+l) w∧Front z s k B} =
  Qni d s k w*Nat.card {y:P (t+1) // Pinned y B l}:=by
 unfold Qni
 rw [←Nat.card_prod]
 apply Qjh (fun z xy=>Link z.val xy.1.val xy.2.val s k B)
 · intro z
   obtain ⟨x,y,u⟩:=Qpr a z.property.2
   obtain ⟨p,q⟩:=(u.Qrm lo small tp).mp z.property.1
   exact ⟨(⟨x,p⟩,⟨y,q⟩),u⟩
 · rintro ⟨⟨x,g⟩,⟨y,h⟩⟩
   obtain ⟨z,u⟩:=Qps a g.1 y
   exact ⟨⟨z,(u.Qrm lo small tp).mpr ⟨g,h⟩,u.front⟩,u⟩
 · exact fun _ _ _ u v=>Subtype.ext (u.unique v)
 · intro z x y u v
   obtain ⟨p,q⟩:=u.factors v
   exact Prod.ext (Subtype.ext p) (Subtype.ext q)
end LastCode
namespace LastCode
variable {b n k l w D c s B:ℕ} {z:P (b+1)}
lemma Front.unique (r:Front z s k B) {s' B':ℕ} (g:Front z s' k B')
 (sb:s< b) (sb':s'< b):s=s'∧B=B':=by
 have e:=inj z (show s< b+1 by omega) (show s'< b+1 by omega)
  (r.endval.trans g.endval.symm)
 obtain ⟨i,is',u⟩:=r.anchor
 obtain ⟨j,js,v⟩:=g.anchor
 have:=r.band j (by omega)
 have:=g.band i (by omega)
 omega
lemma Front.Qre (r:Front z s k B) (sb:s< b) :
 s+B≤ b:=by
 have kb:k+1+B≤ b:=by
  obtain ⟨i,is',e⟩:=r.anchor
  have:=bound z (show i< b+1 by omega); omega
 let f:=fun i=>if Qb z i≤ k then Qb z i else Qb z i-B
 have e:∀ i,i≤ s→ push k B (f i)=Qb z i:=by
  intro i hi
  have:=r.band i hi
  unfold push f; split_ifs<;> omega
 have c:(Finset.range (s+1)).card≤ (Finset.range (b-B+1)).card:=by
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have:=Finset.mem_range.mp hi
    have:=bound z (show i< b+1 by omega)
    apply Finset.mem_range.mpr; unfold f; split<;> omega
  · intro i hi j hj eq
    have:=Finset.mem_range.mp hi
    have:=Finset.mem_range.mp hj
    exact inj z (by omega) (by omega) (by rw [←e i (by omega),← e j (by omega),eq])
 rw [Finset.card_range,Finset.card_range] at c
 omega
lemma Qrj (h:Shape z (k+1+l) w) (size:b=k+1+l+(n+1)) (small:l≤ 1) :
 ∃ s B,Front z s k B∧k< s∧s+1+l< b∧l< B∧s+B≤ b:=by
 obtain ⟨s,sb,p⟩:=Qew z (show k< b+1 by omega)
 have Qz:=h.Qz
 have fst:=h.fst
 have lst:=h.lst
 have s0:s≠0:=by rintro rfl; omega
 have st:s< b:=by
  by_contra! e; have t:s=b:=by omega
  rw [t] at p; omega
 have ht:s+1< b:=by
  by_contra! e; rw [show s=b-1 by omega] at p; omega
 have all:∀ i,i≤ b→ Qb z i≤ k→ i≤ s:=by
  intro i ib ii
  by_contra! gt
  have v:i< b:=by
   by_contra! e; rw [show i=b by omega] at ii; omega
  have:=h.ord s i gt v (by omega) (by omega)
  omega
 have ks:k< s:=by
  let f:=fun i:ℕ=>(z.symm ⟨if i≤ k then i else 0,by split<;> omega⟩).val
  have E:∀ i,i≤ k→ Qb z (f i)=i:=by
   intro i hi; unfold f; rw [Qd,Equiv.apply_symm_apply]; simp [hi]
  have c:(Finset.range (k+1)).card≤ (Finset.range s).card:=by
   apply Finset.card_le_card_of_injOn (fun i=>f i-1)
   · intro i hi
     have e:=E i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
     have t:f i≤ b:=Nat.le_of_lt_succ (Fin.isLt _)
     have:=Finset.mem_range.mp hi
     have:=all (f i) t (by omega)
     apply Finset.mem_range.mpr; change f i-1< s; omega
   · intro i hi j hj eq
     have:=Finset.mem_range.mp hi
     have:=Finset.mem_range.mp hj
     have e:=E i (by omega)
     have g:=E j (by omega)
     have u:f i≠0:=by intro r; rw [r] at e; omega
     have v:f j≠0:=by intro r; rw [r] at g; omega
     change f i-1=f j-1 at eq
     rw [show f i=f j by omega] at e; omega
  rw [Finset.card_range,Finset.card_range] at c; omega
 have more:s+1+l< b:=by
  by_cases u:l=0
  · omega
  obtain ⟨i,ib,v⟩:=Qew z (show k+l< b+1 by omega)
  have lt:i< b:=by
   by_contra! t; rw [show i=b by omega] at v; omega
  have si:s< i:=by
   by_contra! e
   rcases e.eq_or_lt with e|e
   · rw [e] at v; omega
   have:=h.ord i s e st (by omega) (by omega); omega
  have a:=h.Qb7 s st (by omega)
  have e:i≠s+1:=by intro eq; rw [eq] at v; omega
  have f:i≠b-1:=by intro eq; rw [eq] at v; omega
  omega
 let U:=(Finset.range s).filter (fun i=>k+1+l< Qb z i)
 have non:U.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),fst⟩⟩
 obtain ⟨u,hu,least⟩:=Finset.exists_min_image U (Qb z) non
 obtain ⟨us,high⟩:=Finset.mem_filter.mp hu
 have us:=Finset.mem_range.mp us
 let B:=Qb z u-(k+1)
 have eq:Qb z u=k+1+B:=by unfold B; omega
 have r:Front z s k B:=by
  refine ⟨p,⟨u,us,eq⟩,?_,all⟩
  intro i hi
  by_cases low:Qb z i≤ k
  · exact Or.inl low
  have lt:i< s:=by
   by_contra! f; rw [show i=s by omega] at low; omega
  have big:k+1+l< Qb z i:=by
   by_contra! e; have:=h.ord i s lt st e (by omega); omega
  exact Or.inr (eq ▸ least i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,big⟩))
 exact ⟨s,B,r,ks,more,by omega,r.Qre st⟩
end LastCode
noncomputable section
namespace LastCode
variable {b n k l w D c:ℕ} {z:P (b+1)}
def Qhk (k D c:ℕ):=k+D-(c-1)
def Qfh (z:P (b+1)) (k D c:ℕ) :=
 0 < D∧c≤ D∧D≤ b-k-1∧Qhk k D c+c≤ b ∧
   Front z (Qhk k D c) k (b-(Qhk k D c+c))∧Qhk k D c< b
lemma Qi6 {A a:ℕ} (p:Qfh z k D c) (q:Qfh z k A a) :
 D=A∧c=a:=by
 obtain ⟨_,_,_,_,u,h⟩:=p
 obtain ⟨_,_,_,_,v,g⟩:=q
 obtain ⟨e,f⟩:=u.unique v h g
 unfold Qhk at *
 omega
lemma Qna (h:Shape z (k+1+l) w) (size:b=k+1+l+(n+1)) (small:l≤ 1) :
 ∃ D,D< n+1∧∃ c,c< D+1∧Qfh z k D c:=by
 obtain ⟨s,B,r,ks,more,lo,Qre⟩:=Qrj h size small
 let c:=b-B-s
 let D:=s-k+(c-1)
 have eq:Qhk k D c=s:=by unfold Qhk D; omega
 have e:s+c+B=b:=by unfold c; omega
 have dn:D≤ n:=by unfold D; omega
 refine ⟨D,by omega,c,by unfold D; omega,by unfold D; omega,by unfold D; omega,
  by omega,by omega,?_,by omega⟩
 rw [eq,show b-(s+c)=B by omega]; exact r
def Qjf (k w D c:ℕ) :=
 if D=0 then 0 else Qni (Qhk k D c+c) (Qhk k D c) k w
def Qkr (k w D j:ℕ) :=
 ∑ c∈Finset.range (D+1),Qjf k w D c*mult (c-1+1) j
theorem Qn2 (size:b=k+1+l+(n+1)) (small:l≤ 1)
 (dn:D≤ n) (cd:c≤ D) (w:ℕ) :
 Nat.card {z:P (b+1) // Qe3 z (k+1+l) w∧Qfh z k D c} =
 Qjf k w D c *
  ∑ j∈Finset.range (n-D+1),mult (c-1+1) j*Qd9 l (n-D) j:=by
 by_cases zero:D=0
 · have:IsEmpty {z:P (b+1) // Qe3 z (k+1+l) w∧Qfh z k D c} :=
    ⟨fun z=>by have:=z.property.2.1; omega⟩
   rw [Nat.card_of_isEmpty,Qjf,if_pos zero,zero_mul]
 let s:=Qhk k D c
 have sx:s=k+D-(c-1):=rfl
 let t:=n-D+1+l+(c-1)
 have tx:t=n-D+1+l+(c-1):=rfl
 let B:=b-(s+c)
 have bx:B=b-(s+c):=rfl
 have dim:Dim b (s+c) t s B k:=⟨by omega,by omega,by omega,by omega,by omega⟩
 have tag:∀ z:P (b+1),Qfh z k D c↔Front z s k B:=by
  intro z
  exact ⟨fun h=>h.2.2.2.2.1,fun r=>⟨by omega,cd,by omega,by omega,r,by omega⟩⟩
 have eq:Nat.card {z:P (b+1) // Qe3 z (k+1+l) w∧Qfh z k D c} =
  Nat.card {z:P (b+1) // Qe3 z (k+1+l) w∧Front z s k B} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun z=>and_congr_right fun _=>tag z)
 rw [eq,Qn8 dim (by omega) small (by omega),Qjf,if_neg zero,← Qls _ _ _ small]
 unfold Qgy
 rw [show B=n-D+1+l+(c-1)+1-c by omega]
theorem Qm6 (size:b=k+1+l+(n+1)) (small:l≤ 1) (w:ℕ) :
 Nat.card {z:P (b+1) // Qe3 z (k+1+l) w}=rows (Qd9 l) (Qkr k w) n:=by
 let part:=fun D (z:P (b+1))=>Qe3 z (k+1+l) w∧∃ c,c< D+1∧Qfh z k D c
 rw [Qcp _ part (n+1) (by
  intro z
  exact ⟨fun h=>by
   obtain ⟨D,hD,a⟩:=Qna h.2 size small
   exact ⟨D,hD,h,a⟩,fun ⟨_,_,h,_⟩=>h⟩) (by
  rintro z D A ⟨_,_,_,p⟩ ⟨_,_,_,q⟩; exact (Qi6 p q).1),rows]
 refine Finset.sum_congr rfl fun D hd=>?_
 have dn:=Nat.le_of_lt_succ (Finset.mem_range.mp hd)
 rw [Qcp (part D) (fun c z=>Qe3 z (k+1+l) w∧Qfh z k D c) (D+1)
  (by
    intro z
    exact ⟨fun ⟨h,c,t,p⟩=>⟨c,t,h,p⟩,fun ⟨c,t,h,p⟩=>⟨h,c,t,p⟩⟩)
  (fun _ _ _ p q=>(Qi6 p.2 q.2).2)]
 simp only [Qkr,Finset.sum_mul]
 rw [Finset.sum_comm (s:=Finset.range (n-D+1))]
 refine Finset.sum_congr rfl fun c hc=>?_
 rw [Qn2 size small dn (Nat.le_of_lt_succ (Finset.mem_range.mp hc))]
 simp only [Finset.mul_sum,mul_assoc]
end LastCode
end
namespace LastCode
open OMA.S_oeis_a022558 (AvoidsPattern)
def Qqz {N:ℕ} (p:Equiv.Perm (Fin N)) (k m w:ℕ) :=
 AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3] ∧
 (∀ i:Fin N,i.val=k+m→ (p i).val=k) ∧
 (∀ i j,i< j→ (p i).val< k→ (p j).val< k→ p i< p j) ∧
 (∀ i j:Fin N,j.val=i.val+1→ (p i).val< k→ k≤ (p j).val) ∧
 (∀ i:Fin N,i.val=0→ k≤ (p i).val) ∧
 (∀ i:Fin N,i.val+2=N→ k≤ (p i).val) ∧
 w≤ N∧∀ i j:Fin N,i< j→ j.val< w→ p i< p j
lemma Qny {k m b w:ℕ} (eq:b=k+m) (mb:0< m) (p:P (b+1)) :
 Qqz p k m w↔Qe3 p k w:=by
 constructor
 · rintro ⟨a,c,Qz,ord,Qb7,fst,lst,len,run⟩
   have endval:Qb p b=k:=(Qd p (Fin.last b)).trans (Qz _ eq)
   have ne:∀ i,i< b→ Qb p i≠k :=
    fun i hi e=>hi.ne (inj p (by omega) (by omega) (e.trans endval.symm))
   refine ⟨⟨a,c⟩,endval,?_,?_,?_,?_,len,?_⟩
   · intro i j ij jb il jl
     have:=ne i (by omega)
     have:=ne j jb
     let u:Fin (b+1):=⟨i,by omega⟩
     let v:Fin (b+1):=⟨j,by omega⟩
     have e:=ord u v ij (by rw [←Qd]; change Qb p i< k; omega)
      (by rw [←Qd]; change Qb p j< k; omega)
     rw [Fin.lt_def,← Qd,← Qd] at e; exact e
   · intro i ib low
     let u:Fin (b+1):=⟨i,by omega⟩
     let v:Fin (b+1):=⟨i+1,by omega⟩
     have e:=Qb7 u v rfl (by rw [←Qd]; exact low)
     rw [←Qd] at e; exact e
   · have e:=fst ⟨0,by omega⟩ rfl
     rw [←Qd] at e
     exact lt_of_le_of_ne e (Ne.symm (ne 0 (by omega)))
   · have e:=lst ⟨b-1,by omega⟩ (by simp; omega)
     rw [←Qd] at e
     exact lt_of_le_of_ne e (Ne.symm (ne (b-1) (by omega)))
   · intro i j ij jw
     have e:=run ⟨i,by omega⟩ ⟨j,by omega⟩ ij jw
     rw [Fin.lt_def,← Qd,← Qd] at e; exact e
 · rintro ⟨⟨a,c⟩,g⟩
   refine ⟨a,c,?_,?_,?_,?_,?_,g.len,?_⟩
   · intro i hi; rw [←Qd,hi,← eq,g.Qz]
   · intro i j ij il jl
     rw [←Qd] at il jl
     have jb:j.val< b:=by
      by_contra! e; rw [show j.val=b by omega,g.Qz] at jl; omega
     rw [Fin.lt_def,← Qd,← Qd]
     exact g.ord _ _ ij jb il.le jl.le
   · intro i j ji il; rw [←Qd] at il
     rw [←Qd,ji]; exact g.Qb7 _ (by omega) il
   · intro i h; rw [←Qd,h]; exact g.fst.le
   · intro i h; rw [←Qd,show i.val=b-1 by omega]; exact g.lst.le
   · intro i j ij jw; rw [Fin.lt_def,← Qd,← Qd]; exact g.run _ _ ij jw
theorem Qk5 (k l n w:ℕ) (small:l≤ 1) :
 Nat.card {p:P (k+1+l+1+(n+1)) // Qqz p (k+1+l) (n+1) w} =
  rows (Qd9 l) (Qkr k w) n:=by
 refine Eq.trans ?_ (Qm6 (b:=k+1+l+1+n) (by omega) small w)
 exact Nat.card_congr (Equiv.subtypeEquivRight fun p=>Qny (b:=k+1+l+1+n) (by omega) (by omega) p)
theorem Qn3:Qlg:=by
 intro E h k w
 refine ⟨Qkr k w,fun n=>?_⟩
 rw [h,h]
 exact ⟨congrArg Nat.cast (Qk5 k 0 n w (by omega)),
  congrArg Nat.cast (Qk5 k 1 n w (by omega))⟩
theorem Qqb:H2:=Qjs Qn3
end LastCode
namespace SkewTransfer
open PowerSeries
open OMA.S_oeis_a022558 (AvoidsPattern)
def H1:Prop :=
 let C₀:=fun (n:ℕ) (p:Equiv.Perm (Fin n)) =>
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]
 let J:=fun (n:ℕ) (p:Equiv.Perm (Fin (n+1))) =>
  Nat.card {i:Fin (n+1) // p.symm (Fin.last n)< i ∧
   ∀ u v,p.symm (Fin.last n)< u→ u< i→ i≤ v→ p v< p u}
 let A:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j}:ℤ)
 let B:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j ∧
    p.symm (Fin.last n)≤ p.symm 0}:ℤ)
 ∀ h : ℕ→ ℤ,(∀ n,h n=(Nat.card {p:Equiv.Perm (Fin n) // C₀ n p}:ℤ)) →
   let F:=mk h
   let H:=mk (fun n=>h (n+1))
   ∃ Y:PowerSeries ℤ,H*Y=H-F ∧
     (∀ j,A j=F*Y^j)∧(∀ j,B j=Y^j)
def H2 : Prop :=
 let C₀:=fun (n:ℕ) (p:Equiv.Perm (Fin n)) =>
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]
 let J:=fun (n:ℕ) (p:Equiv.Perm (Fin (n+1))) =>
  Nat.card {i:Fin (n+1) // p.symm (Fin.last n)< i ∧
   ∀ u v,p.symm (Fin.last n)< u→ u< i→ i≤ v→ p v< p u}
 let A:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j}:ℤ)
 let B:=fun (j:ℕ)=>mk fun n =>
  (Nat.card {p:Equiv.Perm (Fin (n+1)) // C₀ _ p∧J n p=j ∧
    p.symm (Fin.last n)≤ p.symm 0}:ℤ)
 ∀ E : ℕ → ℕ→ ℕ→ ℤ,
   (∀ k m w,E k m w=(Nat.card {p:Equiv.Perm (Fin (k+1+m)) //
     AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]∧(∀ i:Fin (k+1+m),i.val=k+m→ (p i).val=k) ∧
     (∀ i j,i< j→ (p i).val< k→ (p j).val< k→ p i< p j) ∧
     (∀ i j:Fin (k+1+m),j.val=i.val+1→ (p i).val< k→ k≤ (p j).val) ∧
     (∀ i:Fin (k+1+m),i.val=0→ k≤ (p i).val) ∧
     (∀ i:Fin (k+1+m),i.val+2=k+1+m→ k≤ (p i).val) ∧
     w≤ k+1+m∧∀ i j:Fin (k+1+m),i< j→ j.val< w→ p i< p j}:ℤ)) →
   ∀ k w N:ℕ,
     let e:=fun r=>mk fun n=>E r (n+1) w
     ∃ (r:ℕ→ PowerSeries ℤ) (u v:PowerSeries ℤ),
       e (k+1)=(∑ j∈Finset.range N,r j*A j)+X^N*u ∧
       X * (e (k+2)+2*e (k+1)) =
         (∑ j∈Finset.range N,r j*(A j-B j+B (j+1)))+X^N*v
lemma Qi8 {A B:ℕ→ PowerSeries ℤ} {F H Y:PowerSeries ℤ}
 (hy:H*Y=H-F) (ha:∀ j,A j=F*Y^j) (hb:∀ j,B j=Y^j)
 (j:ℕ):H*(A j-B j+B (j+1))=(H-1)*A j:=by
 rw [ha,hb,hb,pow_succ']
 calc
  _=(H*F-H+H*Y)*Y^j:=by ring
  _=_:=by rw [hy]; ring
lemma transfer {A B:ℕ→ PowerSeries ℤ} {F H Y P Q:PowerSeries ℤ}
 (hy:H*Y=H-F) (ha:∀ j,A j=F*Y^j) (hb:∀ j,B j=Y^j)
 (mix : ∀ N:ℕ,∃ (r:ℕ→ PowerSeries ℤ) (u v:PowerSeries ℤ),
   P=(∑ j∈Finset.range N,r j*A j)+X^N*u ∧
   X * (Q+2*P) =
     (∑ j∈Finset.range N,r j*(A j-B j+B (j+1)))+X^N*v) :
 H*(X*(Q+2*P))=(H-1)*P:=by
 apply PowerSeries.ext
 intro n
 obtain ⟨r,u,v,hp,hq⟩:=mix (n+1)
 rw [hq,hp,mul_add,mul_add (H-1),mul_left_comm H (X^(n+1)),
  mul_left_comm (H-1) (X^(n+1)),map_add,map_add,coeff_X_pow_mul',
  coeff_X_pow_mul',if_neg (Nat.not_succ_le_self n),if_neg (Nat.not_succ_le_self n)]
 rw [Finset.mul_sum,Finset.mul_sum]
 have hs:(∑ j∈Finset.range (n+1),H*(r j*(A j-B j+B (j+1)))) =
  ∑ j∈Finset.range (n+1),(H-1)*(r j*A j):=by
  refine Finset.sum_congr rfl fun j _=>?_
  rw [mul_left_comm H,Qi8 hy ha hb,mul_left_comm (H-1)]
 rw [hs]
lemma extract {h:ℕ→ ℤ} {p q:ℕ→ ℤ}
 (hzero:h 1=1)
 (eq:mk (fun n=>h (n+1))*(X*(mk q+2*mk p)) =
   (mk (fun n=>h (n+1))-1)*mk p) (m:ℕ) :
 ∑ j∈Finset.range (m+1),h (j+1)*q (m-j) =
 ∑ j∈Finset.range (m+1),(h (j+2)-2*h (j+1))*p (m-j):=by
 let H:=mk fun n=>h (n+1)
 let L:=mk fun n=>h (n+2)
 have shift : H - 1=X*L:=by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero=>rw [map_sub,coeff_zero_one,coeff_zero_X_mul,show coeff 0 H=h 1 from coeff_mk _ _,hzero,sub_self]
  | succ n => rw [map_sub,coeff_one,if_neg (Nat.succ_ne_zero n),sub_zero,coeff_succ_X_mul]
              simp only [H,L,coeff_mk]
 have heq:X*(H*mk q)=X*((L-2*H)*mk p):=by
  change H*(X*(mk q+2*mk p))=(H-1)*mk p at eq
  rw [shift] at eq
  calc
   _=H*(X*(mk q+2*mk p))-X*(2*H*mk p):=by ring
   _=_:=by rw [eq]; ring
 have e:=congrArg (coeff (m+1)) heq
 rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_mul,coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>coeff i H*coeff j (mk q)),
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>coeff i (L-2*H)*coeff j (mk p))] at e
 simp only [H,L,map_sub,two_mul,map_add,coeff_mk] at e
 simpa only [two_mul] using e
theorem main:H1→ H2→ OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H2:=by
 intro dist mix h E hh hE k m w
 have hc:∀ n,h n 0=(Nat.card {p:Equiv.Perm (Fin n) //
  AvoidsPattern p ![2,1,4,3]∧AvoidsPattern p ![4,1,5,2,6,3]}:ℤ):=by
  intro n
  rw [hh]
  simp
 obtain ⟨Y,hy,ha,hb⟩:=dist (fun n=>h n 0) hc
 have h1:h 1 0=1:=by
  rw [hc]
  have h4:∀ p:Equiv.Perm (Fin 1),AvoidsPattern p ![2,1,4,3]:=by
   rintro p ⟨f,_⟩
   have:=f.injective (Subsingleton.elim (f 0) (f 1))
   exact absurd this (by decide)
  have h6:∀ p:Equiv.Perm (Fin 1),AvoidsPattern p ![4,1,5,2,6,3]:=by
   rintro p ⟨f,_⟩
   have:=f.injective (Subsingleton.elim (f 0) (f 1))
   exact absurd this (by decide)
  simp [h4,h6]
 cases m with
 | zero=>simp
 | succ m =>
   have e:=extract (h:=fun n=>h n 0) (p:=fun n=>E (k+1) (n+1) w)
    (q:=fun n=>E (k+2) (n+1) w) h1 (transfer hy ha hb (mix E hE k w)) m
   have hs:∀ j∈Finset.range (m+1),m+1-j=m-j+1:=by
    intro j hj
    have:=Finset.mem_range.mp hj
    omega
   refine Eq.trans (Finset.sum_congr rfl ?_) (e.trans (Finset.sum_congr rfl ?_))
   · intro j hj
     rw [hs j hj]
   · intro j hj
     rw [hs j hj]
end SkewTransfer
theorem Qit:OMA.R_oeis_a022558_R1_H2_R1_H3_R1.H2 :=
 SkewTransfer.main LastCode.H1 LastCode.Qqb
end
theorem OMA.solution:type_of% @OMA.S_oeis_a022558.main :=
 OMA.R_oeis_a022558_R1.main Qof
  (OMA.R_oeis_a022558_R1_H2_R1.main Qle Qld
    (OMA.R_oeis_a022558_R1_H2_R1_H3_R1.main Qiu Qit)
    Qlc)
