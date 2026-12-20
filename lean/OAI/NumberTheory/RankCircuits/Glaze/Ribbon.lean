module
-- OAI.NumberTheory.EllipticRank changes: flash shift depends only on registry within each tile.
public import OAI.NumberTheory.RankCircuits.Glaze.Iris
public import OAI.NumberTheory.RankCircuits.Ramp.Errand

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open EC NSA Igneous Ramp ScaleSeq Growth

variable {E : Env}

private lemma spin_bound {J : Job E} {r : Rack}
    (p : Pt ≃+ Pt) (i : r.Level) (z : Grid J.d) :
    let y := Grid.ofPair.symm (drift p (r.chop J i z))
    max |(y.1.valMinAbs:ℝ)| |(y.2.valMinAbs:ℝ)| ≤ J.d * ‖p z‖ := by
  dsimp only
  rw [← grid_distance]
  change _ * ‖p (r.cut J i • (z : Pt))‖ ≤ _
  rw [map_nsmul]
  refine (mul_le_mul_of_nonneg_left (norm_nsmul_le ..) (by positivity)).trans ?_
  rw [←mul_assoc,←Nat.cast_mul, Rack.side_cut]

/-- Chop arm at one hue. -/
@[internal] def ribbon (v : Hue E) (i : Level) : Arm E i :=
  ★[j := job E]((drift (E.auto (j.arch v.embedding))).trans Grid.ofPair.symm)

lemma ribbon_bound (r : Row) (v : Hue E) (z : GridM E) :
    radius (stepLine E r (ribbon v (rowLevel r)) z) ≤ ray v z := by
  standardize
  exact spin_bound ..

lemma shift_inset (r : Row) (i : Col) (z : GridM E) :
    shift (ipair r i) z = actorShift (opack fun _ => inset r i z) := by
  standardize
  unfold nudge; congr 1
  funext b x; simp [tap,Pi.single_apply]

lemma Flash.quiet {r : Row} {t : ℝˢ} {v : Hue E} {f : Actor E ⟶ᵢ Actor E}
    (h : Flash r t v f) (b ρ) :
    ∃ (i : Col) (z : GridM E), (∀ a, ifst a = b → ifst (isnd a) = ρ →
      actorShift (opack fun _ => inset r i z) a = f a) ∧
      (QS 1000000000).Mod
        (radius (stepLine E r (ribbon v (rowLevel r)) z) ^ 2 * price E r t i) := by
  obtain ⟨i,z,e,q⟩ := h b ρ
  rw [shift_inset] at e
  have nn : 0 ≤ radius (stepLine E r (ribbon v (rowLevel r)) z) :=
    le_max_of_le_left (abs_nonneg _)
  exact ⟨i,z,e,by trop [price_pos E r t i, ribbon_bound r v z]⟩

end OAI.NumberTheory.RankCircuits.Glaze
