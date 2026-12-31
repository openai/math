module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Sky.Orbit
import OAI.NumberTheory.Langlands.SessionTurn

/-! Rotation lookup and shift criterion. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
namespace Record

open Geometry.Langlands LinearAlgebra.Langlands
open _root_.NumberField _root_.Filter Vertical Panel Session
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)

variable (fit : A.Fits)

lemma put_first (i x σ) :
    (((R.reg false).e i).put x).comap (A.roll fit (R.n i) σ)
      = ((R.reg false).e i).put (x.comap (A.wheel fit (R.n i) σ)) := by
  rw [R.put_reg, R.put_reg]
  rfl

lemma put_second (i x σ) :
    (((R.reg true).e i).put x).comap (A.roll fit (R.n i) σ)
      = ((R.reg true).e i).put x := by
  rw [R.put_reg]
  change (x.prod ((0 : BookPoint _).comap (A.wheel fit (R.n i) σ))).comap (R.flip i true) = _
  rw [BookPoint.comap_zero]

lemma yCell_first {g g' : AbsGal F} {i a a' σ}
    (h : A.Congr (R.n i) (R.mark g' i a') (σ * R.mark g i a)) (o) :
    (R.yCell o false g i a).comap (A.roll fit (R.n i) σ) =
      R.yCell o false g' i a' := by
  rw [yCell, yCell, R.put_first, ← Reading.point_comap]
  have prim (g) : PrimitiveVec ((R.tile o i).tail ∘ A.row (R.n i) g) :=
    (A.primitive_row _ g).map (R.tile o i).tail
  congr 2
  rw [yRead, yRead, yvec, yvec, A.row_eq h]
  apply Reading.ext
  change (Reading.part _).comap _ = _
  rw [Tile.peek_part _ _ (prim ..), Tile.peek_part _ _ (prim ..)]
  ext x y
  rw [Partn.same_comap, Partn.same_ofFun, Partn.same_ofFun]
  unfold Tile.peeks
  simp_rw [A.wheel_dot]

variable {R} [Session.API] [Session.Moves] {ψ : AbsGal F} (p : R.Band ψ)

lemma Band.roll_neg (b) : p.roll fit (R.reg b).neg = (R.reg b).neg := by
  let z := R.put b fun _ => .const (-1)
  have h : R.S.Mild z := (R.reg b).mild_neg
  change R.S.turn _ _ (R.S.book z) = R.S.book z
  rw [R.S.turn_book p.clean h]
  apply Eq.trans _ (R.S.spec.eval_book p.clean h)
  congr 1
  funext i j
  unfold z Record.put Band.spool
  cases b
  · rw [R.put_first, BookPoint.comap_const]
  · rw [R.put_second]

variable [BookAPI] [FrameAPI] [TileAPI]
variable {v : FinPlace F} (s : R.Sky v) {m : ℕ → ℝ}

theorem Sky.criterion (hm : R.Height m)
    (h : ∀ (o : Cut) (b : Bool), ∃ m', R.Height m' ∧ ∃ z : AbsGal F, ∀ g,
      p.roll fit (R.y o b (s.grid m) g) = R.y o b (s.grid m') (z*g)) :
    p.roll fit (s.ray (both R.base)) = s.ray (both R.base) := by
  let o := front false
  have ho : A.Full o.post := fit _
  have t := R.S.ops.turn p.clean (p.spool fit)
  have e (b) : p.roll fit (s.ray (R.peak b)) = s.ray (R.peak b) := by
    obtain ⟨m', hm', z, hz⟩ := h o b
    apply Eq.trans _ (s.orbit hm' o ho z b).1.symm
    rw [(s.orbit hm o ho 1 b).1]
    unfold Band.roll Record.loud
    rw [frameSum_isometry t.isometry t.zero (R.S.turn_surj p.clean _)]
    congr 1
    funext j
    apply (hz _).trans
    simp only [Function.comp_apply, ArrayPair.ykey, one_mul]
  have d (b) : p.roll fit (s.ray (R.base b)) = s.ray (R.base b) := by
    rw [← (s.recovery b).symm.add]
    exact (t.add ..).trans (congrArg₂ _ (e b) (p.roll_neg fit b))
  rw [(s.axes fit false).2]
  exact (t.add ..).trans (congrArg₂ _ (d _) (d _))

theorem sees_single (hv : v ∈ R.T) (hc : IsConj v.aFrob ψ) (hm : R.Height m)
    (hm' : R.Height (fun i => m i + Real.log v.q)) :
    ∃ l : R.Lens fit, l.Sees ψ := by
  choose ℓ hℓ using fun i => R.single i v hv ψ hc
  let s : R.Sky v := ⟨hv, ℓ, _, hm⟩
  let p : R.Band ψ := {
    J := R.Slot
    split := fun i => (ℓ i).view 0 1
    σ := fun _ _ => ψ
    conj := fun _ _ => .refl _
    approx := fun _ _ => ⟨.refl _, .refl _⟩ }
  refine ⟨s.lens fit, p, s.criterion fit p hm ?_⟩
  have e o b g :
      p.roll fit (R.y o b (s.grid m) g) =
      R.S.eval (s.grid m g) (fun i a => (R.yCell o b g i a).comap (A.roll fit (R.n i) ψ)) :=
    (R.S.ops.turn_const p.clean (fun i => A.roll fit (R.n i) ψ) _).trans
      (R.S.gate_eval (s.clean m g) (R.calm_y _ _ _) _)
  rintro o (_|_)
  · refine ⟨_, hm', ψ, fun g => (e ..).trans ?_⟩
    unfold y
    apply Eq.trans _ (R.S.eval_aligns (s.clean m g) _ (R.calm_y _ _ _))
    · exact congrArg _ (funext fun i => funext fun a => R.yCell_first fit
        (by unfold mark; rw [mul_assoc]; exact ⟨.refl _, .refl _⟩) _)
    apply Aligns.of_rate R.tiny
    filter_upwards [hm.window, hm'.window] with i hy hy'
    simpa using! hℓ i 1 hy (by simpa using! hy') g
  · refine ⟨_, hm, 1, fun g => (e ..).trans ?_⟩
    rw [one_mul]
    exact congrArg _ (funext fun _ => funext fun _ => R.put_second fit ..)

theorem sees_multi (live : R.Live) (hv : v ∈ R.T) (hc : IsConj v.aFrob ψ)
    (hm : R.Height (fun i => early (R.n i)))
    (hm' : R.Height (fun i => early (R.n i) + Real.log v.q))
    (ha : R.Height (fun i => 10 * early (R.n i))) :
    (live.lens fit).Sees ψ := by
  let t i := (R.multi i v hv ψ hc).some
  let s : R.Sky v := ⟨hv, fun i => (t i).toLift, _, hm⟩
  let p : R.Band ψ := {
    J := fun i => (t i).J
    split := fun i => (t i).place
    σ := fun i => (t i).σ
    conj := fun i => (t i).conj
    approx := fun i => (t i).approx }
  let P (k : ℕ → ℝ) (g : AbsGal F) : R.S.Layouts (fun i => p.J i × R.Slot i) :=
    fun i => ((t i).both (k i) g).layout
  have snd {k} (hk : R.Height k) g : R.S.Refines (P k g) (s.grid k g) (fun _ => Prod.snd) := by
    apply Aligns.of_eventuallyEq
    filter_upwards [hk.window] with i hi
    exact congrArg Split.layout ((t i).snd hi g)
  let m i := early (R.n i)
  have fst g : R.S.Refines (P m g) p.layout (fun _ => Prod.fst) := by
    apply Aligns.of_eventuallyEq
    filter_upwards [hm.window] with i hi
    exact congrArg Split.layout ((t i).fst hi g)
  have clean g : R.S.Clean (P m g) := R.S.clean_split _
  refine ⟨p, ?_⟩
  change p.roll fit (both R.base) = both R.base
  rw [← s.anchor fit ha (fun g => Aligns.of_rate R.tiny (.of_forall fun i => (t i).anchor g))]
  apply s.criterion fit p hm
  intro o
  have e b g :
      p.roll fit (R.y o b (s.grid m) g) =
      R.S.eval (P m g) (fun i a => (R.yCell o b g i a.2).comap (p.spool fit i a.1)) := by
    unfold y
    rw [← R.S.spec.refines (clean g) (s.clean m g) (snd hm g) (R.calm_y ..)]
    exact R.S.turn_refines_eval (clean g) (fst g) ((R.calm_y ..).comp _) _
  rintro (_|_)
  · refine ⟨_, hm', ψ, fun g => (e ..).trans ?_⟩
    choose f hf hs using fun i => (t i).shift g
    have ref : R.S.Refines (P m g) (P (fun i => m i + Real.log v.q) (ψ*g))
        (fun i a => (a.1, f i a.1 a.2)) := Refines.of_rate R.tiny (.of_forall hs)
    apply Eq.trans _ (R.S.spec.refines (clean g) (s.clean ..)
      (ref.trans (snd hm' _)) (R.calm_y ..))
    exact congrArg _ (funext fun i => funext fun a => R.yCell_first fit (hf i a.1 a.2) _)
  · refine ⟨_, hm, 1, fun g => (e ..).trans ?_⟩
    rw [one_mul]
    apply Eq.trans _ (R.S.spec.refines (clean g) (s.clean ..) (snd hm _) (R.calm_y ..))
    exact congrArg _ (funext fun _ => funext fun _ => R.put_second fit ..)

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record
