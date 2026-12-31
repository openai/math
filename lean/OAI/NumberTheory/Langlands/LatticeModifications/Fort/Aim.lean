module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Shot
public import OAI.NumberTheory.Langlands.LatticeModifications.BrocadeInvoice

/-!
# The wage axis lands in the counter

Prescription of each shot at a Brocade-traded price guarantees an
authorized counter label across the entire width aperture, provided
the individual colors are in the clearance region.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Wall AG Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

/-- A linear-convex step. Width is a non-zero nonnegative weighting, and
we stretch a cost interval by the sum of the weights. -/
private lemma combine {I : Type} [Fintype I] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x : I → ℝ} (hx : 0 ≤ x) (hx' : x ≠ 0)
    (w : I → E) (e : E) (C : PointedCone ℝ E)
    {A y : ℝ} (fund : ∀ i, ∀ v ∈ Set.Icc 0 A, w i - v • e ∈ C)
    (nonneg : 0 ≤ y) (le : y ≤ A * ∑ i, x i) :
    (∑ i, x i • w i) - y • e ∈ C := by
  have pos : 0 < ∑ i, x i := Finset.sum_pos' (fun i _ => hx i) (by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx'
    exact ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hx i) (Ne.symm hi)⟩)
  let v := y / ∑ i, x i
  have hv : v ∈ Set.Icc 0 A :=
    ⟨div_nonneg nonneg pos.le, (div_le_iff₀ pos).mpr le⟩
  have yy : (∑ i, x i) * v = y := mul_div_cancel₀ y pos.ne'
  rw [← yy, mul_smul, Finset.sum_smul, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [← smul_sub]
  exact C.smul_mem (hx i) (fund i v hv)

private lemma live_label {R : Roster} {S : Wall.Shape R} {G : Face}
    (Q : Counter S G) {v : Q.Yaw} {w : Col → ℚ}
    (supp : G.supports w) (nonneg : 0 ≤ qr (G.pack w)) (ne : qr (G.pack w) ≠ 0)
    (eff : VDivR.Effective (Q.costs.cost (qr v)))
    (weak : Q.L (qr (G.pack w)) - Q.M.cl (Q.costs.cost (qr v)) ∈ Q.M.special.gd.weak) :
    Q.ledger.live w v :=
  Q.live_iff.mpr ⟨supp, ⟨nonneg, eff, by
    rwa [Q.H_apply, Q.width_qr, Q.width_label, Q.fee_label]⟩, ne⟩

private lemma aimed_label {R : Roster} {S : Wall.Shape R} {G : Face}
    (Q : Counter S G) (axis : ℚ →+ Q.Yaw) (v : Q.Yaw)
    (hv : ∀ y, axis y = y • v)
    (he : VDivR.Eff (Q.costs.cost (qr v)))
    (w : G → EPicR Q.M.special.gd)
    (hw : ∀ x, Q.L x = ∑ i, x i • w i)
    {A : ℚ} (fund : ∀ i, ∀ y ∈ Set.Icc 0 (A : ℝ),
      w i - y • Q.M.cl (Q.costs.cost (qr v)) ∈ Q.M.special.gd.weak)
    (hne : G.Nonempty) :
    XP.AimsAt G A axis Q.ledger.heading := by
  have hem {y : ℚ} (hy : 0 ≤ y) : VDivR.Eff (Q.costs.cost (qr (axis y))) := by
    rw [hv]
    exact show y • v ∈ Q.costs.E from Q.costs.E.smul_mem ⟨y,hy⟩ he
  refine ⟨fun hy => hem hy, ?_⟩
  intro x y hx
  have nn : 0 ≤ qr (G.pack x) := fun _ => Rat.cast_nonneg.mpr (hx.white.nonneg _)
  have ne : qr (G.pack x) ≠ 0 := by
    intro h
    obtain ⟨c,hc⟩ := hne
    obtain ⟨i,hi⟩ := hx.white.positive c.1 (Finset.mem_image_of_mem _ hc)
    have hg : (c.1, i) ∈ G := by
      by_contra hn
      exact hi.ne' (hx.white.supports _ hn)
    exact hi.ne' (Rat.cast_eq_zero (α := ℝ) |>.mp (congrFun h ⟨_,hg⟩))
  refine live_label Q hx.white.supports nn ne (hem hx.nonneg).effective ?_
  rw [hv, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, map_smul, hw]
  apply combine nn ne _ _ _ fund (Rat.cast_nonneg.mpr hx.nonneg)
  have e : (∑ i : G, qr (G.pack x) i) = ↑(∑ i ∈ G, x i) := by
    rw [Rat.cast_sum]
    exact Finset.sum_attach G (fun i => (x i : ℝ))
  rw [e, ← Rat.cast_mul]
  exact Rat.cast_le.mpr hx.le

namespace Shot

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {y : ℕ → S.QuakeShape} (s : Shot g) (z : g.Tags) (G : Face) (t : Terrain l y)

lemma horizontal (x) :
    (s.counter z G t).L x = s.X.farm.hrz (g.cloth (t.sched.paint G x)) :=
  rfl

theorem aim {A : ℚ} {m : Brocade (g.shape g.base)} {c : m.Seal s.D.A.D} {N U}
    (clear : ∀ i ∈ G, ∀ v ∈ Set.Icc 0 (A : ℝ),
      g.Region m.aperture
        (S.clock.ink (t.sched.side i) (t.sched.color i)) v)
    (hne : G.Nonempty)
    (trade : m.Trade s.D.A c N)
    (price : m.Prices c N U s.X s.cost) :
    XP.AimsAt G A (s.axis z G t) (s.counter z G t).ledger.heading := by
  let ink := fun i : G => S.clock.ink (t.sched.side i) (t.sched.color i)
  refine aimed_label (s.counter z G t) (s.axis z G t) s.v (fun _ => rfl) (trade.eff price)
    (fun i => s.X.farm.hrz (g.cloth (ink i))) ?_ ?_ hne
  · intro x
    rw [horizontal]
    change s.X.farm.hrz (g.cloth (∑ i, x i • ink i)) = _
    simp only [map_sum, map_smul]
    rfl
  · intro i v hv
    exact (clear i i.prop v hv).2.fund (fun _ h => s.k.epoch.armed.width s.X h) trade.pos
      (trade.fund price)

end Shot
end OAI.NumberTheory.Langlands.LatticeModifications.Fort
