module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Smallness

/-!
# Operations on scrolls

Adapted from Schanuel.Presentation Core/Ops/Rep/Cell;
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Matrix

namespace InMat
variable {X Y I : Type} {p : PP X} {q : PP Y} {K : Subfield ℂ}

lemma reindex (h : InMat K p.gen.mat) (e : X ≃ Y) : InMat K (p.reindex e).gen.mat :=
  h.submatrix _ _

lemma push [Fintype X] {M : Matrix Y X ℂ}
    (h : InMat K p.gen.mat) (g : InMat K M) (hs : Surj M) :
    InMat K (p.push M hs).gen.mat := by
  classical
  unfold PP.push Gen.push
  exact (.mul (.blocks .one .zero .zero g) h)

lemma fiber [Fintype X] {r : PP (X ⊕ Y)} (h : InMat K r.gen.mat) :
    InMat K r.fiber.gen.mat :=
  h.submatrix _ _

lemma prod [Fintype X] [Fintype Y] (h : InMat K p.gen.mat) (k : InMat K q.gen.mat) :
    InMat K (p.prod q).gen.mat :=
  (h.kron k).submatrix _ _

lemma sigma_gen [Fintype I] [Nonempty I] {A : I → Type} {g : ∀ i, Gen (A i)}
    (h : ∀ i, InMat K (g i).mat) :
    InMat K (Gen.sigma g).mat := by
  rintro ⟨i,x⟩ s
  by_cases hs : s ∈ Set.range (PortLayout.tag (fun i => (g i).portLayout) i)
  · obtain ⟨t,rfl⟩ := hs
    rw [Gen.sigma_mat_tag]
    exact h i x t
  rw [Gen.sigma_mat_eq_zero g i x s hs]
  exact K.zero_mem

lemma sigma [Fintype I] [Nonempty I] {A : I → Type} {g : ∀ i, PP (A i)}
    (h : ∀ i, InMat K (g i).gen.mat) :
    InMat K (PP.sigma g).gen.mat :=
  (sigma_gen h).submatrix _ _

lemma sum_pp (h : InMat K p.gen.mat) (k : InMat K q.gen.mat) :
    InMat K (p.sum q).gen.mat := by
  apply reindex
  apply sigma
  rintro (_|_)
  · exact h
  · exact k

end InMat

namespace Carded
variable {X Y I : Type} {p : PP X} {q : PP Y} {n l : ℕ} {a b : ℝ}

lemma reindex (h : Carded p.gen n a) (e : X ≃ Y) : Carded (p.reindex e).gen n a :=
  h.rows _ (Equiv.injective _)

lemma push_pp [Fintype X] (h : Carded p.gen n a) (M : Matrix Y X ℂ) (hs : Surj M) :
    Carded (p.push M hs).gen n a := by
  classical
  exact h.push _ (Surj.one.blocks hs)

lemma fiber [Fintype X] {r : PP (X ⊕ Y)} (h : Carded r.gen n a) :
    Carded r.fiber.gen n a :=
  h.rows _ (Equiv.injective _)

lemma prod_pp [Fintype X] [Fintype Y] (h : Carded p.gen n a) (k : Carded q.gen l b) :
    Carded (p.prod q).gen (n*l) (a*b) :=
  (h.prod k).rows _ (Equiv.injective _)

lemma sigma_pp [Fintype I] [Nonempty I] {A : I → Type} {g : ∀ i, PP (A i)} {c : I → ℝ}
    (h : ∀ i, Carded (g i).gen n (c i)) :
    Carded (PP.sigma g).gen (Fintype.card I * n) (∑ i, c i) :=
  (sigma h).rows _ (Equiv.injective _)

lemma sum_pp (h : Carded p.gen n a) (k : Carded q.gen l b) :
    Carded (p.sum q).gen (2 * max n l) (a+b) := by
  have t : ∀ i : Bool, Carded (p.sides q i).gen (max n l) (bif i then b else a)
    | false => h.mono (le_max_left ..) le_rfl
    | true => k.mono (le_max_right ..) le_rfl
  apply reindex
  simpa [add_comm] using sigma_pp t

end Carded

variable {ι : Type}
variable {m : ValuedScale ι} {d e : Bulk ι} {X Y : Frame ι}

namespace Scroll

lemma dim (p : Scroll m d X) : Cap m.U (fun i => X.dim i / d i) :=
  p.size.of_le fun _ => div_le_div_of_nonneg_right (PP.dim_le_size _) (d.pos _).le

@[implicit_reducible]
def rescale (p : Scroll m d X) (h : m.Fits d e) : Scroll m e X :=
  ⟨p.pp, p.size.rescale h, p.rad, p.sites, p.field⟩

@[implicit_reducible]
def reindex (p : Scroll m d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    Scroll m d Y where
  pp i := (p.pp i).reindex (s i)
  size := by simpa using p.size
  rad := p.rad
  sites := p.sites
  field i := (p.field i).reindex _

@[implicit_reducible]
def push (p : Scroll m d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i))
    (k : InMats m.K M) :
    Scroll m d Y where
  pp i := (p.pp i).push (M i) (h i)
  size := p.size.of_le fun i =>
    div_le_div_of_nonneg_right (PP.size_push_le ..) (d.pos i).le
  rad := p.rad
  sites := p.sites
  field i := (p.field i).push (k i) _

@[implicit_reducible]
def fiber (p : Scroll m d (X.sum Y)) : Scroll m d Y where
  pp i := (p.pp i).fiber
  size := by simpa only [PP.size_fiber] using p.size
  rad := p.rad
  sites := p.sites
  field i := (p.field i).fiber

@[implicit_reducible]
def prod (p : Scroll m d X) (q : Scroll m e Y) :
    Scroll m (d * e) (X.prod Y) where
  pp i := (p.pp i).prod (q.pp i)
  size := by simpa only [PP.size_prod] using p.size.prod_bulk q.size fun _ => PP.size_nonneg _
  rad := p.rad.rad_prod q.rad
  sites := p.sites.sites_prod q.sites
  field i := (p.field i).prod (q.field i)

lemma sum_sites {A B : Type} (p : PP A) (q : PP B) :
    (p.sum q).portLayout.sites = p.portLayout.sites ∪ q.portLayout.sites := by
  rw [show (p.sum q).portLayout = PortLayout.sigma (fun i => (p.sides q i).portLayout) from rfl,
    PortLayout.sites_sigma]
  ext
  rw [PortLayout.mem_tagSites, Finset.mem_union, Bool.exists_bool]
  rfl

@[implicit_reducible]
def sum (p : Scroll m d X) (q : Scroll m d Y) : Scroll m d (X.sum Y) where
  pp i := (p.pp i).sum (q.pp i)
  size := by simpa [add_div] using p.size.add q.size
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (m.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PP.rad_sum_le ..) (m.eps_pos i).le
  sites := (p.sites.add q.sites).of_le fun _ => by rw [sum_sites]; exact Finset.card_union_le ..
  field i := (p.field i).sum_pp (q.field i)

@[simp] lemma pp_rescale (p : Scroll m d X) (h : m.Fits d e) :
    (p.rescale h).pp = p.pp := rfl

@[simp] lemma pp_reindex (p : Scroll m d X) (Y s i) :
    (p.reindex Y s).pp i = (p.pp i).reindex (s i) := rfl

@[simp] lemma pp_push (p : Scroll m d X) (Y M h k i) :
    (p.push Y M h k).pp i = (p.pp i).push (M i) (h i) := rfl

@[simp] lemma pp_fiber (p : Scroll m d (X.sum Y)) (i) :
    p.fiber.pp i = (p.pp i).fiber := rfl

@[simp] lemma pp_prod (p : Scroll m d X) (q : Scroll m e Y) (i) :
    (p.prod q).pp i = (p.pp i).prod (q.pp i) := rfl

@[simp] lemma pp_sum (p : Scroll m d X) (q : Scroll m d Y) (i) :
    (p.sum q).pp i = (p.pp i).sum (q.pp i) := rfl

namespace Good

variable {p : Scroll m d X}

lemma rescale (h : p.Good) (s : m.Fits d e) : (p.rescale s).Good := by
  obtain ⟨_,_,hn,ha,h⟩ := h
  exact ⟨_,_,hn,ha.rescale s,h⟩

lemma reindex (h : p.Good) (Y s) : (p.reindex Y s).Good := by
  obtain ⟨_,_,hn,ha,h⟩ := h
  exact ⟨_,_,hn,ha,fun i => (h i).reindex _⟩

lemma push (h : p.Good) (Y M g k) : (p.push Y M g k).Good := by
  obtain ⟨_,_,hn,ha,h⟩ := h
  exact ⟨_,_,hn,ha,fun i => (h i).push_pp _ (g i)⟩

lemma fiber {p : Scroll m d (X.sum Y)} (h : p.Good) : p.fiber.Good := by
  obtain ⟨_,_,hn,ha,h⟩ := h
  exact ⟨_,_,hn,ha,fun i => (h i).fiber⟩

lemma prod {q : Scroll m e Y} (h : p.Good) (k : q.Good) : (p.prod q).Good := by
  obtain ⟨_,_,hn,ha,h⟩ := h
  obtain ⟨_,_,hl,hb,k⟩ := k
  exact ⟨_,_,hn.mul hl,ha.prod_bulk hb (fun i => (k i).nonneg),fun i => (h i).prod_pp (k i)⟩

lemma sum {q : Scroll m d Y} (h : p.Good) (k : q.Good) : (p.sum q).Good := by
  obtain ⟨_,_,hn,ha,h⟩ := h
  obtain ⟨_,_,hl,hb,k⟩ := k
  exact ⟨_,_,(ChargeScale.Polyn.const 2).mul (hn.max hl),
    by simpa only [add_div] using ha.add hb, fun i => (h i).sum_pp (k i)⟩

end Good
end Scroll

namespace BoundedGenerator

@[implicit_reducible]
def rescale (p : BoundedGenerator m d X) (h : m.Fits d e) : BoundedGenerator m e X :=
  ⟨p.gen, p.dim.rescale h, p.rad, p.sites, p.field⟩

@[implicit_reducible]
def prod (p : BoundedGenerator m d X) (q : BoundedGenerator m e Y) : BoundedGenerator m (d * e) (X.prod Y) where
  gen i := (p.gen i).prod (q.gen i)
  dim := p.dim.dim_prod q.dim
  rad := p.rad.rad_prod q.rad
  sites := p.sites.sites_prod q.sites
  field i := (p.field i).kron (q.field i)

@[implicit_reducible]
def push (p : BoundedGenerator m d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i))
    (k : InMats m.K M) :
    BoundedGenerator m d Y where
  gen i := (p.gen i).push (M i) (h i)
  dim := p.dim.of_le fun i =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (h i).card_le) (d.pos i).le
  rad := p.rad
  sites := p.sites
  field i := (k i).mul (p.field i)

@[simp] lemma gen_rescale (p : BoundedGenerator m d X) (h : m.Fits d e) :
    (p.rescale h).gen = p.gen := rfl

@[simp] lemma gen_prod (p : BoundedGenerator m d X) (q : BoundedGenerator m e Y) (i) :
    (p.prod q).gen i = (p.gen i).prod (q.gen i) := rfl

@[simp] lemma gen_push (p : BoundedGenerator m d X) (Y M h k i) :
    (p.push Y M h k).gen i = (p.gen i).push (M i) (h i) := rfl

end BoundedGenerator

/-! Convenience: product with register-dimension bulk. -/

variable {R S : Reg ι}

@[implicit_reducible]
def Scroll.pack (p : Scroll m R.bulk R) (q : Scroll m S.bulk S) :
    Scroll m (R.prod S).bulk (R.prod S) :=
  (p.prod q).rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm)

@[implicit_reducible]
def BoundedGenerator.pack (p : BoundedGenerator m R.bulk R) (q : BoundedGenerator m S.bulk S) :
    BoundedGenerator m (R.prod S).bulk (R.prod S) :=
  (p.prod q).rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm)

@[simp] lemma Scroll.pp_pack (p : Scroll m R.bulk R) (q : Scroll m S.bulk S) (i) :
    (p.pack q).pp i = (p.pp i).prod (q.pp i) := rfl

lemma Scroll.Good.pack {p : Scroll m R.bulk R} {q : Scroll m S.bulk S}
    (h : p.Good) (k : q.Good) : (p.pack q).Good :=
  (h.prod k).rescale _

@[simp] lemma BoundedGenerator.gen_pack (p : BoundedGenerator m R.bulk R) (q : BoundedGenerator m S.bulk S) (i) :
    (p.pack q).gen i = (p.gen i).prod (q.gen i) := rfl

end OAI.NumberTheory.Transcendence.PeriodBounds
