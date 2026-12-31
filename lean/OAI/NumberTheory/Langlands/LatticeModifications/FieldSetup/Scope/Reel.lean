module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.DeformAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Over
import OAI.NumberTheory.Langlands.Witt.FrameResidue

/-!
# Reading regular paired slides via analytic plates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {Z : Type} {t : Z → S.clock.Panel → StringTag p}

local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "J" => Tags.integralDepth p K
local notation "ι" => algebraMap A R

variable {r : Subring (Z → FrameC p)}

local notation "FrY(" z ")" => Tags.Framed (tags (QuakeShape.play a l (t z)) false)

lemma RegularTags.shallow {o : Z} {d : Z → ℝ}
    (h : RegularTags r t o d) : ∃ b > 0, ∀ z i, (t z i).z.val - p.val ∈ Fr.ideal p b := by
  -- Finite intersection over panels
  obtain ⟨c, hc, hc'⟩ := h.deep
  have ind (s : Finset S.clock.Panel) :
      ∃ b > 0, ∀ z i, i ∈ s → (t z i).z.val - p.val ∈ Fr.ideal p b := by
    classical
    induction s using Finset.induction with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a', ha', h'⟩ := ih
      obtain ⟨a, ha, ho⟩ := (t o i).deep
      refine ⟨min (min a c) a', lt_min (lt_min ha hc) ha', fun z j hj => ?_⟩
      have anti : Antitone (Fr.ideal p) := Tags.completeDepth_depth.anti
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have hz := h.small z j
        rw [← Tags.comap_depth, Ideal.mem_comap, map_sub] at ho hz
        rw [map_natCast] at ho
        apply anti (min_le_left ..)
        rw [Tag.z_val]
        simpa using sub_mem (anti (min_le_left a c) ho)
          (anti ((min_le_right a c).trans (hc' z)) hz)
      · exact anti (min_le_right ..) (h' z j hj)
  obtain ⟨b, hb, hb'⟩ := ind Finset.univ
  exact ⟨b, hb, fun _ _ => hb' _ _ (Finset.mem_univ _)⟩

private theorem regular {n : ℕ} {E : Type} {g : Z → Gauge n E R}
    (hl : Gauge.Over r g) {o : Z} {d : Z → ℝ} (hd : ∀ z, 0 < d z)
    (hc : ∀ z, Gauge.Congr (Fr.ideal p (d z)) (g z) (g o)) (e) :
    Regular r (fun z => g z e) := by
  refine ⟨fun _ _ => hl.entry .., fun _ _ => hl.inv_entry .., ?_⟩
  let f := Witt.Frame.red p K
  have e' (z) : Matrix.GeneralLinearGroup.map f (g z e) =
      Matrix.GeneralLinearGroup.map f (g o e) := by
    ext i j
    change f (Gauge.matrix (g z) e i j) = f (Gauge.matrix (g o) e i j)
    rw [← sub_eq_zero, ← map_sub]
    exact Witt.Frame.red_eq_zero (div_pos (hd z) (Digit.logP_pos _))
      (Gauge.congr_iff.mp (hc z) e i j)
  exact fun z z' => (e' z).trans (e' z').symm

/-- Assemble regular extension by paired slide. -/
theorem extends_of_shift {o : Z} {d e : Z → ℝ}
    (ht : RegularTags r t o d) (hr : UniformRing r) (he : ∀ z, 0 < e z)
    {y : ∀ z, FrY(z)}
    (lift : Tags.Framed.Lift (P := a.profile false) r y)
    (alike : ∀ z, Tags.Framed.Alike (Fr.ideal p (e z)) (y o) (y z))
    {L₀ : (a.play l (t o)).Pair} {L : ∀ z, (a.play l (t z)).Pair}
    (hL : ∀ z, Shift (y o) (y z) L₀ (L z)) :
    ExtendsPair r o e L₀ L := by
  refine ⟨⟨?_⟩, (hL o).self, fun z => (hL z).touch (alike z)⟩
  have vertex (s : Bool) (j : (a.profile s).Vertex) :
      ∃ g : Z → Gauge S.n S.Emb R,
        (∀ z, Coset.mk A (g z) = ((L z).string s).lat j) ∧
        ∀ e, Regular r (fun z => g z e) := by
    cases s
    · exact ⟨fun z => (y z).latFrame j, fun z => by rw [← (hL z).left']; rfl,
        regular (lift.lat j) he (fun z => (alike z).lat j)⟩
    · obtain ⟨x, hx⟩ := Coset.mk_surjective ((L₀.string true).lat j)
      refine ⟨fun z => (y o).slideGauge (y z) (a.toLeft j) * x,
        fun z => by rw [(hL z).right, ← hx]; rfl, ?_⟩
      unfold Tags.Framed.slideGauge
      apply regular (o := o) _ he
      · exact fun z => (((alike z).lat _).mul (.refl ..)).mul (.refl ..)
      · exact ((lift.lat _).mul (.const hr.const _)).mul (.const hr.const _)

  obtain ⟨g, hg⟩ := toAuto_surjective L₀.label
  obtain ⟨b, hb, shallow⟩ := ht.shallow
  intro s
  choose v hv hv' using vertex s
  refine ⟨(fun z => {
    h := g
    z := fun i => (t z i).z
    vertex := fun j => v j z
    aux := fun i => (y z).auxFrame i ()
  }), ?_, ?_⟩
  · exact ⟨fun _ _ => rfl, ⟨b, hb, shallow⟩, ht.tag, hv',
      fun i => regular (lift.aux i) he (fun z => (alike z).aux i) ()⟩
  · intro z
    refine ⟨⟨fun _ => rfl, fun _ => hv _ _, fun i => ?_⟩, hg.trans (hL z).label.symm⟩
    change (y z).string.aux i = _
    rw [(hL z).left']
    cases s
    · rfl
    · exact (L z).compat.1 i

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.UniformRing.inv_near_const
    (hr : UniformRing r) (u : Z → Rˣ) (hu : (fun z => (u z).val) ∈ r)
    (a : Rˣ) {d : ℝ} (hd : 0 < d)
    (h : ∀ z, a.val - (u z).val ∈ Fr.ideal p d) :
    (fun z => (u z)⁻¹.val) ∈ r := by
  let c := a⁻¹.val
  have hc := hr.const c
  let f := fun z => 1 - c * (u z).val
  have hf : f ∈ r := sub_mem (one_mem r) (mul_mem hc hu)
  have hfd (z) : f z ∈ Fr.ideal p d := by
    simpa [mul_sub, c] using Ideal.mul_mem_left _ c (h z)
  have app (k : ℕ) : ∃ g ∈ r, ∀ z,
      (u z)⁻¹.val - g z ∈ Fr.ideal p ((k + 1) * d) := by
    have recu (z) : (u z)⁻¹.val = c + f z * (u z)⁻¹.val := by
      simp [f, sub_mul]
    induction k with
    | zero =>
      refine ⟨_, hc, fun z => ?_⟩
      rw [recu z, add_sub_cancel_left, Nat.cast_zero, zero_add, one_mul]
      exact Ideal.mul_mem_right _ _ (hfd z)
    | succ k ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      refine ⟨_, add_mem hc (mul_mem hf hg), fun z => ?_⟩
      rw [recu z, Pi.add_apply, Pi.mul_apply, add_sub_add_left_eq_sub, ← mul_sub,
        Nat.cast_succ, add_mul, one_mul, add_comm _ d, Fr.ideal, add_div]
      exact Witt.Frame.mul_mem_ideal (hfd z) (hg' z)
  apply hr.closed
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt (b / d)
  obtain ⟨g, hg, hg'⟩ := app k
  have anti : Antitone (Fr.ideal p) := Tags.completeDepth_depth.anti
  have hb : b ≤ (k+1)*d := (div_le_iff₀ hd).mp (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  exact ⟨_, hg, fun z => anti hb (hg' z)⟩

lemma extend_by_frames {o : Z} {d e : Z → ℝ}
    (ht : RegularTags r t o d) (hr : UniformRing r)
    (he : ∃ b > 0, ∀ z, b ≤ e z)
    {s : Set S.Leg} (h : a.Concord s)
    (fixed : ∀ z i, i ∈ s → t z (.inl i) = t o (.inl i))
    (y : ∀ z, FrY(z))
    (data : Profile.VertexData.Lift (P := a.profile false) r (fun z => (y z).data))
    (data_fixed : s.Nonempty → ∀ z, (y z).data = (y o).data)
    (alike : ∀ z, Tags.Framed.Alike (Fr.ideal p (e z)) (y o) (y z))
    {L₀ : (a.play l (t o)).Pair}
    (hy : (y o).string = L₀.string false) :
    ∃ L : ∀ z, (a.play l (t z)).Pair, ExtendsPair r o e L₀ L ∧
      ∀ z, (y z).string = (L z).string false := by
  choose L hL using fun z => retagShift hy h (fixed z) (y z) (data_fixed · z)
  obtain ⟨b, hb, hb'⟩ := he
  have anti : Antitone (Fr.ideal p) := Tags.completeDepth_depth.anti
  refine ⟨L, extends_of_shift (y := y) ht hr (fun z => hb.trans_le (hb' z)) ?_ alike hL,
    fun z => (hL z).left'⟩
  refine Tags.Framed.lift (P := a.profile false) (Q := fun z => (a.play l (t z)).tags false)
    (I := Fr.ideal p) hr.const ?_ ?_ ?_ ?_
    (fun z => framed_ok (a.play l (t z)) false) y data hb o (y o).close
      (fun z => (alike z).close.mono (anti (hb' z)))
  · intro x hx
    apply hr.closed
    intro c
    obtain ⟨_, hf, hf'⟩ := hx (max c 1) (zero_lt_one.trans_le (le_max_right ..))
    exact ⟨_, hf, fun z => anti (le_max_left c _) (hf' z)⟩
  · intro g hg
    refine hg.shift l.perm Witt.Frame.frob.toRingHom ?_
    intro a ha
    have h' := hr.turn ha 1
    rw [Coil.turn_one] at h'
    exact h'
  · intro i
    exact ht.tag ((a.arr false).panelEquiv i)
  · intro i
    let j := (a.arr false).panelEquiv i
    obtain ⟨c, hc, hc'⟩ := ht.deep
    refine hr.inv_near_const (fun z => (t z j).z) (ht.tag j) (t o j).z hc ?_
    intro z
    apply anti (hc' z)
    have hz := ht.small z j
    rw [← Tags.comap_depth, Ideal.mem_comap, map_sub] at hz
    exact hz

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
