module

public import OAI.NumberTheory.Langlands.Jensen.MarkOn
public import OAI.NumberTheory.Langlands.JensenReg
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Joint Jensen on curves: domains, extra words, sampling
-/

public section

namespace OAI.NumberTheory.Langlands

open Rack BLine Filter Set Topology

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C}

namespace Rack.Word

section
variable {Ω Ω' : Type*} {H : (Ω → ℝ) → Prop} {H' : (Ω' → ℝ) → Prop}
  {g : Gens S Ω} {g' : Gens S Ω'} {x : Ω → S A}

theorem restrict (hx : Word H S g x) (φ : Ω' → Ω)
    (hh : ∀ {h}, H h → H' (fun z => h (φ z)))
    (hg : ∀ {A} {x}, x ∈ g A → Word H' S g' (fun z => x (φ z))) :
    Word H' S g' (fun z => x (φ z)) := by
  induction hx with
  | var hx => exact hg hx
  | const => exact .const _
  | act _ _ ix => exact .act _ ix
  | sum _ _ _ ix iy => exact .sum _ ix iy
  | mul _ _ ix iy => exact .mul ix iy
  | shift h _ ix => exact .shift (hh h) ix

theorem of_shift_imp (hx : Word H S g x) {H' : (Ω → ℝ) → Prop}
    (hh : ∀ {h}, H h → H' h) : Word H' S g x :=
  hx.restrict id hh (fun h => .var h)

theorem lift_eventually (hx : Word H S g x) (φ : Ω → Ω') (l : Filter Ω)
    (hh : ∀ {h}, H h → ∃ h', H' h' ∧ (fun z => h' (φ z)) =ᶠ[l] h)
    (hg : ∀ {A} {x}, x ∈ g A → ∃ y, Word H' S g' y ∧ (fun z => y (φ z)) =ᶠ[l] x) :
    ∃ y, Word H' S g' y ∧ (fun z => y (φ z)) =ᶠ[l] x := by
  induction hx with
  | var hx => exact hg hx
  | const z => exact ⟨_, .const z, EventuallyEq.refl ..⟩
  | act i _ ix =>
    obtain ⟨_,h,k⟩ := ix
    exact ⟨_, .act i h, k.mono fun z e => congrArg _ e⟩
  | sum s _ _ ix iy =>
    obtain ⟨_,h,k⟩ := ix
    obtain ⟨_,h',k'⟩ := iy
    exact ⟨_, .sum s h h', (k.and k').mono fun z e => congrArg₂ _ e.1 e.2⟩
  | mul _ _ ix iy =>
    obtain ⟨_,h,k⟩ := ix
    obtain ⟨_,h',k'⟩ := iy
    exact ⟨_, .mul h h', (k.and k').mono fun z e => congrArg₂ _ e.1 e.2⟩
  | shift s _ ix =>
    obtain ⟨_,h,k⟩ := ix
    obtain ⟨_,h',k'⟩ := hh s
    exact ⟨_, .shift h' h, (k.and k').mono fun z e => congrArg₂ _ e.1 e.2⟩

end

end Rack.Word

namespace Jensen

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U V : Set (BLine K)} {p : BLine K} {g g' : Gens S K} {x : K → S A}

theorem _root_.OAI.NumberTheory.Langlands.Rack.Word.exists_nhds (hx : Expr S (HarmAt p) g x) :
    ∃ W ∈ 𝓝 p, Expr S (HarmOn W) g x := by
  induction hx with
  | var h => exact ⟨_, univ_mem, .var h⟩
  | const z => exact ⟨_, univ_mem, .const z⟩
  | act i _ ix =>
    obtain ⟨_,h,k⟩ := ix
    exact ⟨_, h, .act i k⟩
  | sum s _ _ ix iy =>
    obtain ⟨_,h,k⟩ := ix
    obtain ⟨_,h',k'⟩ := iy
    exact ⟨_, inter_mem h h', .sum s
      (k.of_shift_imp fun h => h.mono inter_subset_left)
      (k'.of_shift_imp fun h => h.mono inter_subset_right)⟩
  | mul _ _ ix iy =>
    obtain ⟨_,h,k⟩ := ix
    obtain ⟨_,h',k'⟩ := iy
    exact ⟨_, inter_mem h h', .mul
      (k.of_shift_imp fun h => h.mono inter_subset_left)
      (k'.of_shift_imp fun h => h.mono inter_subset_right)⟩
  | shift s _ ix =>
    obtain ⟨_,h,k⟩ := ix
    exact ⟨_, inter_mem h s.eventually, .shift (fun _ h => h.2)
      (k.of_shift_imp fun h => h.mono inter_subset_left)⟩

theorem _root_.OAI.NumberTheory.Langlands.Rack.Word.regOn [IsAlgClosed K] (hx : Expr S (HarmOn U) g x)
    (hg : ∀ {A} {x}, x ∈ g A → RegOn U x) :
    RegOn U x := by
  induction hx with
  | var h => exact hg h
  | const z => exact .const z
  | act i _ ix => exact ix.act i
  | sum s _ _ ix iy => exact ix.sum iy s
  | mul _ _ ix iy => exact ix.mul iy
  | shift s _ ix => exact ix.shift s.regOn

theorem _root_.OAI.NumberTheory.Langlands.Rack.Word.harmAt (hx : Expr S (HarmAt p) g x)
    (hg : ∀ {A} {x}, x ∈ g A → HarmAt p (fun z => rk (x z))) :
    HarmAt p (fun z => rk (x z)) := by
  induction hx with
  | var h => exact hg h
  | const => exact harmAt_const ..
  | act _ _ ix => simpa only [LMS.rk_act] using ix
  | @sum A B s x y _ _ ix iy =>
    have h := ((ix.const_mul A.dim).add (iy.const_mul B.dim)).const_mul s.sum.dim⁻¹
    simpa only [← S.rk_sum s, inv_mul_cancel_left₀ s.sum.dim_ne_zero] using h
  | mul _ _ ix iy => simpa only [LMS.rk_mul] using ix.add iy
  | shift s _ ix => simpa only [rk_shift, LMS.mass, one_mul] using ix.add s

namespace On

theorem mono (hg : On S U g) (hs : V ⊆ U) : On S V g where
  reg h := (hg.reg h).mono hs
  rank h := (hg.rank h).mono hs
  test hp := hg.test (hs hp)

theorem of_le (hg : On S U g) (h : g' ≤ g) : On S U g' where
  reg k := hg.reg (h _ k)
  rank k := hg.rank (h _ k)
  test hp _ _ hx := hg.test hp (hx.subst fun k => .var (h _ k))

theorem of_cover (h : ∀ p ∈ U, ∃ W, p ∈ W ∧ On S W g) : On S U g where
  reg hx := .of_cover fun p hp =>
    let ⟨_,hw,hg⟩ := h p hp
    ⟨_,hw,hg.reg hx⟩
  rank hx p hp :=
    let ⟨_,hw,hg⟩ := h p hp
    hg.rank hx p hw
  test hp :=
    let ⟨_,hw,hg⟩ := h _ hp
    hg.test hw

theorem wpshOn (hg : On S U g) (hx : Expr S (HarmOn U) g x) (y : S A) :
    WPSHOn U (fun z => gap (x z) y) :=
  fun p hp => hg.test hp (hx.of_shift_imp fun h => h p hp) y

/-- Local substitution including change of generators off the domain.
Combine with `of_cover` to vary target domain and generators. -/
theorem of_expr_germ [IsAlgClosed K] (hg : On S U g)
    (h : ∀ p ∈ U, ∀ {A} {x}, x ∈ g' A → ∃ y, Expr S (HarmAt p) g y ∧ y =ᶠ[p.cn] x) :
    On S U g' where
  reg hx := .of_cover fun p hp => by
    obtain ⟨y,hy,k⟩ := h p hp hx
    have hy' : Expr S (HarmOn {p}) g y :=
      hy.of_shift_imp (fun h => by rintro _ rfl; exact h)
    exact ⟨{p}, rfl, (hy'.regOn (hg.mono (singleton_subset_iff.mpr hp)).reg).congr
      (by rintro _ rfl; exact k.symm)⟩
  rank hx p hp := by
    obtain ⟨y,hy,k⟩ := h p hp hx
    exact (hy.harmAt fun h => hg.rank h p hp).congr (k.mono fun _ e => congrArg rk e)
  test {p} hp _ _ hx z := by
    obtain ⟨y,hy,k⟩ := hx.lift_eventually id p.cn
      (fun h => ⟨_, h, .refl ..⟩) (h p hp)
    exact (hg.test hp hy z).congr (k.mono fun _ e => congrArg (gap · z) e)

end On

variable {b : Box K}

theorem sample_mem (hx : x ∈ g A) : (fun z : b.Sample => x z) ∈ sample g b A :=
  ⟨x, hx, rfl⟩

theorem _root_.OAI.NumberTheory.Langlands.Rack.Word.in_sample (hx : Expr S (HarmOn b.set) g x) (T : b.Test) :
    In T.test S (sample g b) (fun z : b.Sample => x z) :=
  hx.restrict Subtype.val (fun h => (T.mem_h _).mpr ⟨_, h, rfl⟩) (fun h => .var (sample_mem h))

theorem of_in_sample {T : b.Test} {y : b.Sample → S A}
    (hy : In T.test S (sample g b) y) :
    ∃ x, Expr S (HarmOn b.set) g x ∧ y = fun z : b.Sample => x z := by
  obtain ⟨x,h,k⟩ := hy.lift_eventually (H' := HarmOn b.set) (g' := g)
    Subtype.val ⊤ (fun h => by
      obtain ⟨_,k,rfl⟩ := (T.mem_h _).mp h
      exact ⟨_, k, .refl ..⟩)
    (by rintro _ _ ⟨_,h,rfl⟩; exact ⟨_, .var h, .refl ..⟩)
  exact ⟨x,h,funext (eventually_top.mp k.symm)⟩

theorem RegOn.hasBound_sample {X : Type*} [MetricSpace X] [Zero X] {f : K → X}
    (hf : RegOn U f) (hb : b.set ⊆ U) : HasBound (fun z : b.Sample => f z) :=
  let ⟨_,h⟩ := (hf.mono hb).bounded_of_compact b.isCompact
  .of_dist_le (fun z => h _ z.2)

theorem On.joint (hg : On S U g) (hb : b.set ⊆ U) (T : b.Test) :
    Joint T.test S (sample g b) where
  bounded := by
    rintro _ _ ⟨_,h,rfl⟩
    exact (hg.reg h).hasBound_sample hb
  rank := by
    rintro _ _ ⟨_,h,rfl⟩
    exact T.harmonic ((T.mem_h _).mpr ⟨_, (hg.rank h).mono hb, rfl⟩)
  test hy z := by
    obtain ⟨_,hx,rfl⟩ := of_in_sample hy
    exact T.good ((hg.mono hb).wpshOn hx z)

end Jensen
end OAI.NumberTheory.Langlands
