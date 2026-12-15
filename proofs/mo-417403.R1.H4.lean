import OMAReductions.R_mo_417403_R1

-- Step mo-417403.R1.H4: hypothesis H4 of reduction mo-417403.R1
-- Credit: @survexman
-- Fib := maps with the right lifting property against all monos. Monos lift against Fib by
-- definition; conversely the injective object `injObj A` (a product of right adjoints of the
-- evaluation functors, with values in `Option`) receives a mono from `A`, and its map to the
-- terminal simplicial set lies in Fib, so a lift through `f` forces `f` to be a mono.

namespace OMA.MO417403H4

open OMA.S_mo_417403

theorem homExt {A B : SSet} {f g : SSetHom A B}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have hh : f.app = g.app := funext fun n => funext (h n)
  cases f
  cases g
  cases hh
  rfl

def termS : SSet where
  obj := fun _ => Unit
  map := fun _ x => x
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

def toTerm (X : SSet) : SSetHom X termS where
  app := fun _ _ => ()
  naturality := fun _ _ => rfl

def injObj (A : SSet) : SSet where
  obj := fun m => ∀ n : Nat, SimplexHom n m → Option (A.obj n)
  map := fun φ g => fun n ψ => g n (SimplexHom.comp φ ψ)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

def embed (A : SSet) : SSetHom A (injObj A) where
  app := fun _ a => fun n ψ => some (A.map ψ a)
  naturality := fun φ a => by
    funext n ψ
    show some (A.map ψ (A.map φ a)) = some (A.map (SimplexHom.comp φ ψ) a)
    rw [A.map_comp]

theorem embed_mono (A : SSet) : IsMono (embed A) := by
  intro n x y h
  have h1 := congrFun (congrFun h n) (SimplexHom.id n)
  simp only [embed, Option.some.injEq] at h1
  rwa [A.map_id, A.map_id] at h1

open Classical in
noncomputable def extG {K' K A : SSet} (i : SSetHom K' K) (u : SSetHom K' (injObj A))
    (n : Nat) (k : K.obj n) : Option (A.obj n) :=
  if h : ∃ k', i.app n k' = k then u.app n (Classical.choose h) n (SimplexHom.id n) else none

noncomputable def extL {K' K A : SSet} (i : SSetHom K' K) (u : SSetHom K' (injObj A)) :
    SSetHom K (injObj A) where
  app := fun _ k => fun n ψ => extG i u n (K.map ψ k)
  naturality := fun φ k => by
    funext n ψ
    show extG i u n (K.map ψ (K.map φ k)) = extG i u n (K.map (SimplexHom.comp φ ψ) k)
    rw [K.map_comp]

theorem injFib (A : SSet) {K' K : SSet} (i : SSetHom K' K) (hi : IsMono i) :
    HasLLP i (toTerm (injObj A)) := by
  intro u v _
  refine ⟨extL i u, ?_, homExt fun _ _ => rfl⟩
  apply homExt
  intro m k'
  funext n ψ
  show extG i u n (K.map ψ (i.app m k')) = u.app m k' n ψ
  rw [← i.naturality]
  have h : ∃ k'', i.app n k'' = i.app n (K'.map ψ k') := ⟨_, rfl⟩
  unfold extG
  rw [dif_pos h]
  have hc : Classical.choose h = K'.map ψ k' := hi n _ _ (Classical.choose_spec h)
  rw [hc, u.naturality]
  rfl

end OMA.MO417403H4

open OMA.S_mo_417403 in
theorem OMA.solution : OMA.R_mo_417403_R1.H4 := by
  refine ⟨fun {X S} p => ∀ {K' K : SSet} (i : SSetHom K' K), IsMono i → HasLLP i p, ?_⟩
  intro A B f
  constructor
  · intro hf X S p hp
    exact hp f hf
  · intro hf
    obtain ⟨l, hl, -⟩ := hf (OMA.MO417403H4.toTerm (OMA.MO417403H4.injObj A))
      (fun i hi => OMA.MO417403H4.injFib A i hi) (OMA.MO417403H4.embed A)
      (OMA.MO417403H4.toTerm B) (OMA.MO417403H4.homExt fun _ _ => rfl)
    intro n x y hxy
    apply OMA.MO417403H4.embed_mono A n
    have hx := congrFun (congrFun (congrArg SSetHom.app hl) n) x
    have hy := congrFun (congrFun (congrArg SSetHom.app hl) n) y
    show (OMA.MO417403H4.embed A).app n x = (OMA.MO417403H4.embed A).app n y
    rw [← hx, ← hy]
    show l.app n (f.app n x) = l.app n (f.app n y)
    rw [hxy]
