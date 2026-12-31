module

public import OAI.NumberTheory.Langlands.EMeasuredRetract
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Lab
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Carry cuts through a germ retraction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EMeasuredRetract

open scoped Ac
open Filter

variable {A B : Ac.{0}} [Tensor A] [Tensor B] [Abel A] [Abel B] [Measured A] [Measured B]
variable {F : TFun A B} {I : Type} {l : Filter I} (r : EMeasuredRetract l F)
variable {X Y : A}

/-- Return a cut. -/
def returnCut (p : Sb (F X)) (i : I) : Sb X :=
  (r.g.map p.incl i ≫ₐ r.ret.back X i).range

theorem returnCut_range {Z : B} (a : Mor Z (F X)) :
    ∀ᶠ i in l, r.returnCut a.range i = (r.g.map a i ≫ₐ r.ret.back X i).range := by
  filter_upwards [r.exact a.short_factor, r.g.map_seq a.factor a.range.incl] with i h e
  rw [a.factor_incl] at e
  rw [e, Mor.seq_assoc, h.epic.range_seq]
  rfl

theorem returnCut_sub (p : Sb X) :
    ∀ᶠ i in l, r.returnCut (F.sub p) i = p := by
  filter_upwards [r.returnCut_range (F.map p.incl), r.ret.iso p.obj, r.ret.natural p.incl]
    with i e h n
  exact e.trans (by rw [n, h.epic.range_seq, Sb.range_incl])

theorem returnCut_top (X : A) :
    ∀ᶠ i in l, r.returnCut (X := X) ⊤ i = ⊤ := by
  simpa only [AF.sub_top] using r.returnCut_sub (⊤ : Sb X)

theorem returnCut_rank (p : Sb (F X)) :
    ∀ᶠ i in l, rk (r.returnCut p i) = rk p := by
  filter_upwards [r.exact p.short, r.ret.iso X, r.length p.obj] with i h k len
  exact ((Langlands.len A).rk_monic (h.monic.seq k.monic)).trans len

theorem returnCut_push (a : Mor X Y) (p : Sb (F X)) :
    ∀ᶠ i in l, r.returnCut ((F.map a).push p) i = a.push (r.returnCut p i) := by
  filter_upwards [r.returnCut_range (p.incl ≫ₐ F.map a),
    r.g.map_seq p.incl (F.map a), r.ret.natural a] with i e h n
  rw [Mor.range_seq, Sb.range_incl, h, Mor.seq_assoc, n, ← Mor.seq_assoc, Mor.range_seq] at e
  exact e

theorem returnCut_mono {p q : Sb (F X)} (hp : p ≤ q) :
    ∀ᶠ i in l, r.returnCut p i ≤ r.returnCut q i := by
  filter_upwards [r.g.map_seq (Sb.ofLE hp) q.incl] with i e
  rw [Sb.ofLE_incl] at e
  rw [returnCut, e, Mor.seq_assoc]
  exact Mor.range_seq_le ..

variable [TensorMeasured A]

theorem returnCut_tensor (p : Sb (F X)) (q : Sb (F Y)) :
    ∀ᶠ i in l,
      r.returnCut ((F.mul X Y).hom.push (p.tensor q)) i =
        (r.returnCut p i).tensor (r.returnCut q i) := by
  filter_upwards [r.returnCut_range ((p.incl ⊗ₐ q.incl) ≫ₐ (F.mul X Y).hom),
    r.g.map_seq (p.incl ⊗ₐ q.incl) (F.mul X Y).hom, r.g.iso_mul p.obj q.obj,
    r.g.mul_nat p.incl q.incl, r.ret.mul X Y] with i e h m n b
  rw [Mor.range_seq, h, Mor.seq_assoc, ← m.epic.range_seq, ← Mor.seq_assoc,
    ← n, Mor.seq_assoc, b, ← tMap_seq] at e
  exact e.trans (Mor.range_tensor ..)

theorem returnCut_cyl (p : Sb (F X)) (Y : A) :
    ∀ᶠ i in l,
      r.returnCut ((F.mul X Y).hom.push ((tRight (F Y)).sub p)) i =
        (tRight Y).sub (r.returnCut p i) := by
  filter_upwards [r.returnCut_tensor p (Y := Y) ⊤, r.returnCut_top Y] with i e h
  rwa [Sb.tensor_top, h, Sb.tensor_top] at e

theorem returnCut_lcyl (X : A) (q : Sb (F Y)) :
    ∀ᶠ i in l,
      r.returnCut ((F.mul X Y).hom.push ((tLeft (F X)).sub q)) i =
        (tLeft X).sub (r.returnCut q i) := by
  filter_upwards [r.returnCut_tensor (X := X) ⊤ q, r.returnCut_top X] with i e h
  rwa [Sb.top_tensor, h, Sb.top_tensor] at e

end OAI.NumberTheory.Langlands.EMeasuredRetract

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open scoped Ac
open Filter

variable {C D : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D]
  [Measured C] [Measured D] [TensorMeasured C]
variable {I : C → Type} {A : Type}

/-- A simulation in a tensor extension. -/
structure Film (l : Filter A) (lab : A → Lab I) (s : Size I)
    (F : TFun C D) where
  cut {X} (x : I X) : Sb (F X)
  rank {X} (x : I X) : rk (cut x) = s x
  old {X} (x : I X) (z : Sb X) :
    (∀ᶠ a in l, (lab a).cut x = (tLeft (lab a).H).sub z) → cut x = F.sub z
  sends {X Y} (x : I X) (y : I Y) (g : Mor X Y) :
    (∀ᶠ a in l, ((lab a).H ◁ₐ g).push ((lab a).cut x) ≤ (lab a).cut y) →
      (F.map g).push (cut x) ≤ cut y
  left {X Y} (x : I X) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).left x Y = (lab a).cut z) →
      (F.mul X Y).hom.push ((tRight (F Y)).sub (cut x)) = cut z
  right {X Y} (y : I Y) (z : I (X ⊗ₒ Y)) :
    (∀ᶠ a in l, (lab a).right X y = (lab a).cut z) →
      (F.mul X Y).hom.push ((tLeft (F X)).sub (cut y)) = cut z

theorem Film.simulates {l : Filter A} {lab : A → Lab I} {s : Size I} {F : TFun C D}
    (φ : Film l lab s F) (r : F.HasEMeasuredRetract) :
    ∃ f, f.NeBot ∧ CountableInterFilter f ∧ Simulates l lab s f := by
  obtain ⟨J,g,_,_,⟨e⟩⟩ := r
  let σ (j : J) : Sim I := fun x => e.returnCut (φ.cut x) j
  refine ⟨g.map σ, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro X x
    apply eventually_map.mpr
    exact (e.returnCut_rank (φ.cut x)).mono fun _ h => h.trans (φ.rank x)
  · intro X x z hz
    apply eventually_map.mpr
    simp only [σ, φ.old x z hz]
    exact e.returnCut_sub z
  · intro X Y x y a ha
    apply eventually_map.mpr
    filter_upwards [e.returnCut_mono (φ.sends x y a ha), e.returnCut_push a (φ.cut x)] with i h h'
    exact h'.ge.trans h
  · intro X Y x z hz
    apply eventually_map.mpr
    filter_upwards [e.returnCut_cyl (φ.cut x) Y] with i h
    rw [φ.left x z hz] at h
    exact h.symm
  · intro X Y y z hz
    apply eventually_map.mpr
    filter_upwards [e.returnCut_lcyl X (φ.cut y)] with i h
    rw [φ.right y z hz] at h
    exact h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
