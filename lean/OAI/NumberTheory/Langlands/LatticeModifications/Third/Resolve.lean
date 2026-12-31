module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Resolve

/-!
# Saturation of actual envelopes in length semantics

As in `../PressureRoots/Resolve` for anchor charts.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open ArithmeticIntersections Arith PressureRoots Filter

section General
variable {I : Type} {Y : I → Type} {Ω : Type} [MeasurableSpace Ω]
  {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, BT (L i)]

-- At nonpositive constant ceilings, all offers are swallowed by the reference.
private lemma upper {d : Drawer Y L} {a : Assay Y Ω} {q : Filter I} [q.NeBot]
    {r : I → Reading Ω} {V : ℝ}
    (h : d.Receipt a q r) (sd : d.Small q) (pos : 0 < V)
    (reg : ∀ c, a.Regular q r (fun _ => c))
    (sat : a.Saturates q r V) : a.Upper q r V := by
  intro c
  rcases lt_or_ge 0 c with hc | hc
  · exact ⟨reg c, V, le_rfl, (sat c hc).2.2.hasDerivWithinAt⟩
  have free (x : ℝ) (hx : x ≤ 0) : a.pressure q r (fun _ => x) = 0 := by
    obtain ⟨z, env⟩ := h.exists_envelope _ (reg x)
    refine tendsto_nhds_unique (h.length (reg x) env) (tendsto_const_nhds.congr' ?_)
    filter_upwards [sd] with i hi
    have e : d.deposit (fun _ => x) z i = d.o i := by
      refine le_antisymm (Duration.choosePile_le.mpr ⟨le_rfl, fun y _ => ?_⟩) (d.le_deposit ..)
      exact (shift_mono_right _ hx).trans (by rw [shift_zero]; exact hi y)
    simp [Drawer.toll, e]
  exact ⟨reg c, 0, pos.le,
    (hasDerivAt_const c (0:ℝ)).hasDerivWithinAt.congr
      (fun x hx => free x ((show x < c from hx).le.trans hc)) (free _ hc)⟩

end General

namespace Result

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {w : Word l} {P : AnchorCharts l w.shape w.a}
  [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] {f : Festival B T R}
  (res : Result (studio S f p) w P)
  {I : Type} {U : UFrame I} {r : Run I w} {s : Span I} (hr : r.Valid U.f)
  (hs : (studio S f p).Allowed r.station w.a U.f s)

local notation "A" => Lab.sample (studio S f p) r.station w.a (P.tier r.station) s

include res hr hs

private lemma absolute {L : I → Type*}
    [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, BT (L i)]
    {d : Drawer (r.station.poses w.a) L} {rd}
    (records : d.Records ((studio S f p).assay r.station w.a .joint s) rd)
    (sd : d.Small U.f) :
    d.Absolute A U.f w.volume True := by
  have := hr.ci
  obtain ⟨sound, reg, sat⟩ := res.saturation U r s hr hs
  have receipt := Drawer.receipt (show d.Records A rd from records) sound
  exact receipt.absolute sd (upper receipt sd w.volume_pos (reg rd) (sat rd)) (fun _ => sat rd)

public theorem atMean :
    (globalDrawer r.station w.a f s).Absolute A U.f w.volume True :=
  absolute res hr hs (global_records _ _ _ _ _)
    (Lab.Trial.mean_small (w := w) (f := f) ⟨I, r, U, hr, s, hs, .joint⟩)

public theorem atEval [Complete B.R] (e : I → (B.prime p).Eval) :
    (evalDrawer r.station w.a f s e).Absolute A U.f w.volume True :=
  absolute res hr hs (eval_records _ _ _ _ _ e)
    (Lab.Trial.eval_small (w := w) (f := f) ⟨I, r, U, hr, s, hs, .joint⟩ e)

end Result

end OAI.NumberTheory.Langlands.LatticeModifications.Third
