import OMAReductions.R_arxiv_2205_09237_R1

-- Step arxiv-2205.09237.R1.H2: hypothesis H2 of reduction arxiv-2205.09237.R1
-- Escalante (1973): the clique operator preserves the clique-Helly property.
-- Proof: in a clique-Helly graph every clique of K(G) is a star {A | v ∈ A}
-- (pairwise intersecting family has a common vertex v; the star is complete;
-- maximality). Pairwise intersecting stars have pairwise adjacent centres,
-- which lie in one maximal clique C (finite graph), and C is in every star.

open OMA.S_arxiv_2205_09237 in
theorem OMA.solution : OMA.R_arxiv_2205_09237_R1.H2 := by
  classical
  intro G hfin hH
  have key : ∀ Q : Clique (cliqueGraph G), ∃ v : G.Vertex,
      ∀ A : Clique G, A ∈ Q.val ↔ v ∈ A.val := by
    intro Q
    obtain ⟨hne, hcl, hmax⟩ := Q.2
    obtain ⟨v, hv⟩ := hH Q.val hne (by
      intro A hA B hB
      by_cases hAB : A = B
      · subst hAB
        simpa using A.2.1
      · exact (hcl hA hB hAB).2)
    have hstar : (cliqueGraph G).graph.IsClique {A : Clique G | v ∈ A.val} := by
      intro A hA B hB hAB
      exact ⟨hAB, v, hA, hB⟩
    have heq := hmax {A : Clique G | v ∈ A.val} (fun A hA => hv A hA) hstar
    refine ⟨v, fun A => ?_⟩
    rw [← heq]
    rfl
  choose f hf using key
  intro F hFne hFint
  let S : Set G.Vertex := f '' F
  have hS : G.graph.IsClique S := by
    rintro _ ⟨Q, hQ, rfl⟩ _ ⟨Q', hQ', rfl⟩ hne
    obtain ⟨A, hA, hA'⟩ := hFint Q hQ Q' hQ'
    exact A.2.2.1 ((hf Q A).1 hA) ((hf Q' A).1 hA') hne
  have hfinS : {T : Set G.Vertex | G.graph.IsClique T}.Finite := Set.toFinite _
  obtain ⟨C, hSC, hCmax⟩ := hfinS.exists_le_maximal (a := S) hS
  obtain ⟨Q0, hQ0⟩ := hFne
  let C' : Clique G := ⟨C, ⟨f Q0, hSC ⟨Q0, hQ0, rfl⟩⟩, hCmax.1,
    fun T hCT hT => le_antisymm (hCmax.2 hT hCT) hCT⟩
  refine ⟨C', fun Q hQ => ?_⟩
  exact (hf Q C').2 (hSC ⟨Q, hQ, rfl⟩)
