module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper.Harvest

/-! Minor variant of harvest_cup with the stage map defined only on the pixel. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper
open AG Space GD _root_.CategoryTheory Pixel

variable {k : Type} [Field k] {X : Space k} {G : GD X}
  {s : Pixel G} {r : ℕ} {H : Hasse s r} {n : ℤ} (h : H.Proper n)
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k] (z : ECy s.space (n + r))

variable [ChartedAPI k] {O : Space k} {J : GD O} {f : s.space ⟶ O}

/-- Cost formula. -/
lemma reap {v : Cup.Values O} (hv : Cup.Cuts J v v) (hx : Charted X) (ha : G.Airy)
    (st : Cup.Stage J s.gd f) (hp : H.line ∈ Cup.port _) :
    v.app s.gd f (List.replicate r H.line) z =
      H.q ^ r * v.app (H.step r).gd (narrow (H.sub r) ≫ f) [] (h.harvest z) := by
  let cost := v.app s.gd f (List.replicate r H.line) z
  let P := fun i (t : Pixel G) (e : t ≤ s) m (y : ECy t.space m) =>
    cost = H.q ^ (i : ℕ) * v.app t.gd (narrow e ≫ f)
      (List.replicate (r-i) (linePull (down e) H.line)) y
  suffices P r _ (H.sub r) n (h.harvest z) by simpa [P]
  refine h.harvest_induction z P ?_ ?_
  · simp [P, cost, narrow_rfl, linePull_refl]
  intro i hi y ih m em
  let D := H.cut ⟨i, by omega⟩
  let L := linePull (down (H.sub i)) H.line
  have e : L = H.q • D.cl := (H.cut_line ⟨i, by omega⟩).symm
  have lp : L ∈ Cup.port _ := Cup.port_pull hp _
  have dp : D.cl ∈ Cup.port _ :=
    ((Cup.port _).smul_mem_iff h.pos.ne').mp (e ▸ lp)
  have dm := h.dim_step (show i+1 ≤ r from hi)
  rw [← em] at dm
  have st' : Cup.Stage J (H.step i).gd (narrow (H.sub i) ≫ f) :=
    (stage_narrow hx ha (H.sub i)).comp st
  have cut := hv.cut st' (h.dim_step hi.le) ((H.step _).space_charted hx) dm (by omega)
    (closed_narrow hx (h.step_le i)) (down _) (cart_down hx ha _)
    D (h.vanishing hx hi.le).subset dp
    (ls := List.replicate (r-(i+1)) L)
    (List.forall_mem_replicate.mpr (Or.inr lp)) y
  rw [List.map_replicate, show linePull (down (h.step_le i)) L = _ from
    (linePull_trans _ (down (H.sub i)) H.line).symm, down_trans] at cut
  change cost = _ * v.app _ _ (List.replicate (r-i) L) y at ih
  rw [show r-i = (r-(i+1))+1 by omega, List.replicate_succ,
    show L :: _ = (H.q • D.cl) :: List.replicate (r-(i+1)) L from congrArg (· :: _) e,
    v.smul, cut, smul_eq_mul, ← mul_assoc, ← pow_succ] at ih
  exact ih

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper
