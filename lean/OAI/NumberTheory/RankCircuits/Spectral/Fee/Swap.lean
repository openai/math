module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Responsive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M N : Loss V} {X Y : V.Pt}
  {w : Weights} {Z : Pin → V.Pt}

theorem by_thin {a b c : G.R} (m : g.Mod c.val)
    (h : ∀ t : G.R, Fat g t → t ≤ 1/2 → a ≤ₐ[g.v] b + t*c) :
    a ≤ₐ[g.v] b := by
  by_contra! no
  let d := min 1 (a-b)
  have hd : Fat g d := by rtrop +zetaDelta
  have hd₁ : d ≤ 1 := min_le_left ..
  let t := d / (2 * max c 1)
  have p : Fat g t := by unfold t; rtrop
  have tc : t * max c 1 = d/2 := by unfold t; cash
  have q : t ≤ 1/2 := by cash -zeta [p.pos]
  xrtrop only [tc, p, h t p q, show d ≤ a-b from min_le_right .., hd]

variable [A.BoxCompact]

/-- To compare optima it can suffice to compare costs at optimizers exposing
both costs. -/
theorem opt_join_bound
    (ml : Mute S L) (mm : Mute S M)
    (mod : g.Mod (L (M.prox w Z)).val)
    (h : ∀ N, Exposed g S L N → Exposed g S M N →
      L (N.prox w Z) ≤ₐ[g.v] M (N.prox w Z)) :
    L.optimum w Z ≤ₐ[g.v] M.optimum w Z := by
  apply by_thin mod
  intro t p q
  let N := t • L + (1-t) • M
  have c := h N ⟨t,p,(ml.smul _).inl (mm.smul _)⟩
    ⟨1-t,by rtrop,(ml.smul _).inr (mm.smul _)⟩
  have e (X) : N X = t * L X + (1-t) * M X := by
    unfold N; rw [add_apply, smul_apply, smul_apply]; cash [p.pos]
  have n : L.optimum w Z ≤ₐ[g.v] N.optimum w Z := by
    apply optimum_le_of
    rw [e]
    xrtrop only [c,p,q]
  have d := N.prox_le w Z (M.prox w Z)
  unfold optimum at n ⊢
  xrtrop only [n,d,e (M.prox w Z),p,M.nonneg (M.prox w Z)]

/-- Given exposed cost L and prospective swap M, construct a simultaneous
exposure at a nearby optimizer using equality at simultaneous exposures. -/
theorem Studio.swap (s : Studio g S Z) (l : Exposed g S L N)
    (mm : Mute S M) (mod : g.Mod (M (N.prox w Z)).val)
    (h : ∀ T, Exposed g S N T → Exposed g S M T →
      L (T.prox w Z) =ₐ[g.v] M (T.prox w Z)) :
    ∃ T, Exposed g S N T ∧ Exposed g S M T ∧
      (T.prox w Z).Near g (N.prox w Z) ∧
      M (T.prox w Z) =ₐ[g.v] L (N.prox w Z) := by
  obtain ⟨a,p,q⟩ := l
  have l : Exposed g S L N := ⟨a,p,q⟩
  let T := (a/2) • L + (a/2) • M + q.rest
  have both : Exposed g S ((a/2) • L + (a/2) • M) T :=
    (((l.small.smul _).add (mm.smul _)).inl q.mute_rest).exposed
  have em : Exposed g S M T :=
    (mm.into_scale (a := a/2) (by rtrop)).trans
      (((l.small.smul _).inr (mm.smul _)).exposed.trans both)
  have en : Exposed g S N T := by
    have k : Exposed g S (a • L + q.rest) T :=
      (((l.small.from_scale p.mod).scale_right (a := a/2) (by rtrop)).trans
        ((l.small.smul _).inl (mm.smul _)).exposed).plus q.mute_rest.refl.exposed
    rwa [← q.rebuild] at k
  have e (X) : T X = N X + a/2 * (M X - L X) := by
    unfold T
    rw [add_apply, add_apply,q.rest_apply,smul_apply,smul_apply,smul_apply]
    cash [p.pos]
  have matchCost (U) (tu : Exposed g S T U) : T (U.prox w Z) =ₐ[g.v] N (U.prox w Z) := by
    rw [e]
    rtrop only [h U (en.trans tu) (em.trans tu),p]
  have b : T.optimum w Z ≤ₐ[g.v] N.optimum w Z := by
    refine opt_join_bound en.big en.small ?_ (fun U tu _ => (matchCost U tu).le)
    rw [e]
    rtrop only [mod,p,s.cost_mod w N,l.mod (s.cost_mod w N)]
  have c : (N.prox w Z).Near g (T.prox w Z) := by
    apply And.left ∘ s.close
    unfold optimum at b ⊢
    rtrop only [b,matchCost T en.big.refl.exposed]
  exact ⟨T,en,em,c.symm,(h T en em).symm.trans
    (((l.trans en).responsive s w).eq (l.responsive s w) c.symm)⟩

end OAI.NumberTheory.RankCircuits.Arena.Loss
