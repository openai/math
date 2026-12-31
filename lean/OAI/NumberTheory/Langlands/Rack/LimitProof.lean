module

public import OAI.NumberTheory.Langlands.Rack.LimitAPI
import OAI.NumberTheory.Langlands.Rack.LimitRow
import OAI.NumberTheory.Langlands.Words
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Joint tests through resizings and ultralimits

The word lifting in the varying-category case uses both the qualifier
`Steady` (steady variation over sample space, cf. `LimitRow`) and
the freedom to change representing rows a.e.
-/

namespace OAI.NumberTheory.Langlands.Rack
namespace LimitProof

open Filter

/-- Keep centered continuous generators only. -/
theorem sound {D : Ac} [Tensor D] [Rows D] {T : LMS D} {Ω : Type*}
    [TopologicalSpace Ω] {J : JensenTest Ω}
    {g} (jg : Joint J T g) :
    Sound J T (fun A ↦ {x | x ∈ g A ∧ Continuous x ∧ ∀ s, T.Centered (x s)}) where
  toJoint := jg.mono (fun _ _ h ↦ h.1)
  continuous hx := hx.2.1
  centered hx := hx.2.2

section Resize
variable {C : Ac} [Tensor C] [Rows C]
  {S T : LMS C} {p : S.Section} {c : ℝ} (f : LMS.Resize p c T)
  {Ω : Type*} {J : JensenTest Ω} {g : Gens S Ω} {A : Row C}

theorem resize_word {y : Ω → T A}
    (hy : In J T (fun A ↦ (fun x s ↦ f (x s)) '' g A) y) :
    ∃ x, In J S g x ∧ (fun s ↦ f (x s)) = y := by
  induction hy with
  | var hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨_, .var hx, rfl⟩
  | const z =>
    obtain ⟨x, rfl⟩ := f.surjective z
    exact ⟨_, .const x, rfl⟩
  | act e _ ih =>
    obtain ⟨_, hx, rfl⟩ := ih
    exact ⟨_, .act e hx, funext fun _ ↦ f.map_act _ _⟩
  | sum a _ _ ih jh =>
    obtain ⟨_, hx, rfl⟩ := ih
    obtain ⟨_, hy, rfl⟩ := jh
    exact ⟨_, .sum a hx hy, funext fun _ ↦ f.map_sum ..⟩
  | mul _ _ ih jh =>
    obtain ⟨_, hx, rfl⟩ := ih
    obtain ⟨_, hy, rfl⟩ := jh
    exact ⟨_, .mul hx hy, funext fun _ ↦ f.map_mul ..⟩
  | shift hh _ ih =>
    obtain ⟨_, hx, rfl⟩ := ih
    refine ⟨_, .shift (J.h.smul_mem c⁻¹ hh) hx, funext fun s ↦ ?_⟩
    rw [f.map_shift, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ f.pos.ne']

theorem lip : LipschitzWith ⟨c, f.pos.le⟩ (f.toFun : S A → T A) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (f.dist_eq x y).le

theorem resize_gap (x y : S A) : gap (f x) (f y) = c * gap x y := by
  rw [gap_eq, gap_eq, ← f.map_sup, f.rk_eq, f.rk_eq]
  ring

theorem resize (hg : Joint J S g) :
    Joint J T (fun A ↦ (fun x s ↦ f (x s)) '' g A) where
  bounded := by
    rintro _ _ ⟨_, hx, rfl⟩
    exact (hg.bounded hx).afterLip (lip f)
  rank := by
    rintro _ _ ⟨_, hx, rfl⟩
    simp_rw [f.rk_eq]
    rw [Mean.const_mul, Mean.sub, Mean.const, hg.rank hx]
  test hy z := by
    obtain ⟨x, hx, rfl⟩ := resize_word f hy
    obtain ⟨w, rfl⟩ := f.surjective z
    simp_rw [resize_gap]
    rw [Mean.const_mul]
    exact mul_le_mul_of_nonneg_left (hg.test hx w) f.pos.le

theorem square (he : ∀ ⦃A⦄ (x : S A), S.Centered x → T.Centered (f (S.mul x x))) :
    Preserves S T (fun A ↦ A * A) (fun x ↦ f (S.mul x x)) := by
  intro _ _ _ _ _ hg
  refine ⟨_, sound (resize f hg.toJoint.on_words), fun A x hx ↦ ?_⟩
  refine ⟨⟨_, Word.mul (.var hx) (.var hx), rfl⟩, ?_, fun s ↦ he _ (hg.centered hx s)⟩
  exact (lip f).continuous.comp ((S.continuous_mul A A).comp
    ((hg.continuous hx).prodMk (hg.continuous hx)))

end Resize

variable {I Ω : Type} {u : Ultrafilter I}

section Fixed

variable {C : Ac.{0}} [Tensor C] [Rows C] [TopologicalSpace Ω]
  {S : I → LMS C} {T : LMS C} (L : LMS.Limit u S T)
  (J : JensenTest Ω) (g : ∀ i, Gens (S i) Ω) {A : Row C}

def fixed : Gens T Ω :=
  fun A ↦ {z | ∃ x : ∀ i, Ω → S i A,
    Steady u x ∧ (∀ s, (L.row A).Rep (fun i ↦ x i s) (z s)) ∧
    ∀ᶠ i in u, In J (S i) (g i) (x i)}

variable {J g}

theorem fixed_word (hj : J.Regular) {z : Ω → T A}
    (hz : In J T (fixed L J g) z) : z ∈ fixed L J g _ := by
  induction hz with
  | var h => exact h
  | const w =>
    obtain ⟨x, r⟩ := (L.row _).surj w
    exact ⟨_, Steady.const x, fun _ ↦ r, Eventually.of_forall fun _ ↦ .const _⟩
  | act e _ ih =>
    obtain ⟨_, k, r, m⟩ := ih
    exact ⟨_, k.act (fun _ ↦ e), fun s ↦ L.rep_act (r s) e, m.mono fun _ ↦ Word.act e⟩
  | sum h _ _ ih jh =>
    obtain ⟨_, k, r, m⟩ := ih
    obtain ⟨_, k', r', m'⟩ := jh
    exact ⟨_, k.sum k' (fun _ ↦ h), fun s ↦ L.rep_sum (r s) (r' s) h,
      (m.and m').mono fun _ p ↦ .sum h p.1 p.2⟩
  | mul _ _ ih jh =>
    obtain ⟨_, k, r, m⟩ := ih
    obtain ⟨_, k', r', m'⟩ := jh
    exact ⟨_, k.mul k', fun s ↦ L.rep_mul (r s) (r' s),
      (m.and m').mono fun _ p ↦ .mul p.1 p.2⟩
  | shift hh _ ih =>
    obtain ⟨_, k, r, m⟩ := ih
    exact ⟨_, k.shift hj hh, fun s ↦ (L.row _).rep_shift (r s) _,
      m.mono fun _ ↦ Word.shift hh⟩

theorem fixed_tested (hj : J.Regular) (jg : ∀ᶠ i in u, Joint J (S i) (g i)) {z : Ω → T A}
    (hz : In J T (fixed L J g) z) : Tested J z := by
  obtain ⟨_, k, r, m⟩ := fixed_word L hj hz
  exact tested_limit hj jg _ k r m

end Fixed

section Vary

variable {C : I → Ac.{0}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{0}} [Tensor D] [Rows D]
  {R : Row.Limit u C D} {S : ∀ i, LMS (C i)} {T : LMS D}
  (L : LMS.VLimit R S T)
  (J : JensenTest Ω) (g : ∀ i, Gens (S i) Ω)
  {b : ∀ i, Row (C i)} {A : Row D}

section
variable [TopologicalSpace Ω]

def vary : Gens T Ω :=
  fun A ↦ {z | ∃ a, ∃ ha : R.Rep a A, ∃ x : ∀ i, Ω → S i (a i),
    Steady u x ∧ (∀ s, (L.row ha).Rep (fun i ↦ x i s) (z s)) ∧
    ∀ᶠ i in u, In J (S i) (g i) (x i)}

variable {J g}

theorem at_row {z : Ω → T A}
    (hz : z ∈ vary L J g _) (hb : R.Rep b A) :
    ∃ y : ∀ i, Ω → S i (b i),
      Steady u y ∧ (∀ s, (L.row hb).Rep (fun i ↦ y i s) (z s)) ∧
      ∀ᶠ i in u, In J (S i) (g i) (y i) := by
  obtain ⟨a, ha, x, k, r, m⟩ := hz
  have aux (i) (B : Row (C i)) :
      ∃ y : Ω → S i B, a i = B →
        (∀ s t, dist (y s) (y t) ≤ dist (x i s) (x i t)) ∧
        (∀ s, x i s ≍ y s) ∧
        (In J (S i) (g i) (x i) → In J (S i) (g i) y) := by
    by_cases h : a i = B
    · subst B
      exact ⟨x i, fun _ ↦ ⟨fun _ _ ↦ le_rfl, fun _ ↦ .rfl, id⟩⟩
    · exact ⟨fun _ ↦ 0, fun h' ↦ (h h').elim⟩
  choose y hy using fun i ↦ aux i (b i)
  have e := (R.rep_iff ha).mp hb
  exact ⟨y, k.dom (e.mono fun i h ↦ (hy i h).1),
    fun s ↦ L.rep_congr hb (r s) (e.mono fun i h ↦ (hy i h).2.1 s),
    (e.and m).mono fun i p ↦ (hy i p.1).2.2 p.2⟩

theorem vary_word (hj : J.Regular) {z : Ω → T A}
    (hz : In J T (vary L J g) z) : z ∈ vary L J g _ := by
  induction hz with
  | var h => exact h
  | @const A w =>
    obtain ⟨a, ha⟩ := R.surj A
    obtain ⟨x, r⟩ := (L.row ha).surj w
    exact ⟨a, ha, _, Steady.const x, fun _ ↦ r, Eventually.of_forall fun _ ↦ .const _⟩
  | act e _ ih =>
    obtain ⟨_, ha, _, k, r, m⟩ := ih
    obtain ⟨_, hb, f, hf⟩ := R.exists_iso ha e
    exact ⟨_, hb, _, k.act f, fun s ↦ L.rep_act hb (r s) e f hf,
      m.mono fun _ ↦ Word.act _⟩
  | sum h _ _ ih jh =>
    obtain ⟨_, ha, _, k, r, m⟩ := ih
    obtain ⟨_, hb, h'⟩ := R.exists_same ha h
    obtain ⟨_, k', r', m'⟩ := at_row L jh hb
    exact ⟨_, R.rep_sum ha hb h h', _, k.sum k' h', fun s ↦ L.rep_sum (r s) (r' s) h h',
      (m.and m').mono fun _ p ↦ .sum _ p.1 p.2⟩
  | mul _ _ ih jh =>
    obtain ⟨_, ha, _, k, r, m⟩ := ih
    obtain ⟨_, hb, _, k', r', m'⟩ := jh
    exact ⟨_, R.rep_mul ha hb, _, k.mul k', fun s ↦ L.rep_mul (r s) (r' s),
      (m.and m').mono fun _ p ↦ .mul p.1 p.2⟩
  | shift hh _ ih =>
    obtain ⟨_, ha, _, k, r, m⟩ := ih
    exact ⟨_, ha, _, k.shift hj hh, fun s ↦ (L.row _).rep_shift (r s) _,
      m.mono fun _ ↦ Word.shift hh⟩

theorem vary_tested (hj : J.Regular) (jg : ∀ᶠ i in u, Joint J (S i) (g i)) {z : Ω → T A}
    (hz : In J T (vary L J g) z) : Tested J z := by
  obtain ⟨_, ha, _, k, r, m⟩ := vary_word L hj hz
  exact tested_limit hj jg _ k r m

end
end Vary

theorem regular_finite [TopologicalSpace Ω] [Finite Ω] [DiscreteTopology Ω]
    (J : JensenTest Ω) : J.Regular where
  tight ε he := by
    refine ⟨Set.univ, isCompact_univ, ?_⟩
    simpa [Mean.mass] using he
  continuous _ := continuous_of_discreteTopology

end LimitProof

open Filter LimitProof in
public theorem limitAPI : LimitAPI where
  joint_vlimit_finite {I Ω} _ {_ _} _ _ {_} _ _ {_ _ _} L {J g} hg := by
    let : TopologicalSpace Ω := ⊥
    let : DiscreteTopology Ω := ⟨rfl⟩
    refine ⟨_, Tested.joint (fun _ _ ↦ vary_tested L (regular_finite J) hg), ?_⟩
    intro a A ha x y m r
    exact ⟨a, ha, x, steady_limit_finite _ r, r, m.mono fun _ ↦ Word.var⟩
  joint_resize f _ _ _ hg := resize f hg
  preserves_square := square
  preserves_vlimit {_ u _} _ _ {_} _ _ {_} _ _ {_ _ _ _} L _ _ hr f hp hd _ hc he := by
    intro _ _ J hj g hg
    choose g' h' pf using fun i ↦ hp i hj hg
    have jg := Eventually.of_forall (f := u.toFilter) (fun i ↦ (h' i).toJoint)
    refine ⟨_, sound (Tested.joint (fun _ _ ↦ vary_tested L hj jg)), ?_⟩
    intro A x hx
    have c := hg.centered hx
    refine (fun h ↦ ⟨h, (vary_tested L hj jg (.var h)).cont, fun s ↦ hc _ (c s)⟩) ?_
    refine ⟨_, hr A, (fun i s ↦ f i (x s)), ?_, fun s ↦ he _ (c s),
      Eventually.of_forall fun i ↦ .var (pf i hx)⟩
    exact (Steady.fixed (hg.continuous hx) (hg.bounded hx)).dom
      (Eventually.of_forall fun i s t ↦ hd i _ _ (c _) (c _))
  sound_rebase {I Ω} _ {u _} _ _ {_ _ _} L {_ c} f _ hj _ hg := by
    have jg := Eventually.of_forall (f := u.toFilter) (fun i ↦ resize (f i) hg.toJoint)
    refine ⟨_, sound (Tested.joint (fun _ _ ↦ fixed_tested L hj jg)), ?_⟩
    intro A x y z hx hy d r hz
    refine (fun h ↦ ⟨h, (fixed_tested L hj jg (.var h)).cont, hz⟩) ?_
    refine ⟨_, ?_, r, Eventually.of_forall fun i ↦ .var ⟨_, hy i, rfl⟩⟩
    refine (Steady.fixed (hg.continuous hx) (hg.bounded hx)).dom_mul (abs_nonneg c)
      (Eventually.of_forall fun i s t ↦ ?_)
    rw [(f i).dist_eq, abs_of_pos (f i).pos]
    exact mul_le_mul_of_nonneg_left (d ..) (f i).pos.le

end OAI.NumberTheory.Langlands.Rack
