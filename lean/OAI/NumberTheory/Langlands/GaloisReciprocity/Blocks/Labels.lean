module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.PlaceLaw
public import OAI.NumberTheory.Langlands.ClosureHom.Coset
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.PlacesFiber
import OAI.NumberTheory.Langlands.Place.Prolongation

/-! Place independence and connected conjugacy. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (f : ClosureHom F E) (v : FinPlace F)

/-- Places over v in the auxiliary field. -/
abbrev Posts := v.toPlace.Fiber f.base

/-- Place given by prolongation z (embedding into the local algebraic closure
is the canonical one after z⁻¹). -/
def post (z : AbsGal F) : Posts f v :=
  ⟨f.locPlace v.loc z⁻¹, (f.restrict_locPlace ..).trans v.toPlace.ofLocal_comp⟩

lemma post_onto : Function.Surjective (post f v) := by
  rintro ⟨w, h⟩
  obtain ⟨z, he⟩ := f.exists_locPlace v.loc v.toPlace.denseRange_loc w
    (h.trans v.toPlace.ofLocal_comp.symm)
  exact ⟨z⁻¹, Subtype.ext (by simpa [post])⟩

variable {f v}

lemma post_eq_iff {x y} :
    post f v x = post f v y ↔
      ∃ t h, h ∈ f.range ∧ x = h * y * v.loc.galMap t := by
  rw [Subtype.ext_iff, post, post, f.locPlace_eq_iff v.loc v.toPlace.denseRange_loc]
  constructor
  · rintro ⟨t, s, e⟩
    refine ⟨t, (f.galMap s)⁻¹, f.range.inv_mem ⟨_, rfl⟩, ?_⟩
    rw [← inv_mul_eq_iff_eq_mul] at e
    rw [← e]; group
  · rintro ⟨t, h, hh, rfl⟩
    obtain ⟨s, hs⟩ := f.range.inv_mem hh
    refine ⟨t, s, ?_⟩
    rw [show f.galMap s = h⁻¹ from hs]; group

lemma post_move (hn : f.range.Normal) (v : FinPlace F) (g : AbsGal F) :
    ∃ e : Equiv.Perm (Posts f v), ∀ z, post f v (g * z) = e (post f v z) := by
  choose r hr using post_onto f v
  let a w := post f v (g * r w)
  have key z : post f v (g*z) = a (post f v z) := by
    generalize he : post f v z = w
    obtain ⟨t, h, hh, rfl⟩ := post_eq_iff.mp (he.trans (hr w).symm)
    exact post_eq_iff.mpr ⟨t, _, hn.conj_mem _ hh g, by group⟩
  have onto : Function.Surjective a := by
    intro w
    refine ⟨post f v (g⁻¹ * r w), ?_⟩
    rw [← key, mul_inv_cancel_left, hr]
  exact ⟨Equiv.ofBijective a (Finite.surjective_iff_bijective.mp onto), key⟩

variable {G K A : Type} [Group G] [Group K] [Group A]
variable (i : K →* G) (p : G →* A) (r : AbsGal F →* G)

/-- Connected label at a place given by prolongation z: inside K,
connected conjugate of the given normalized class x transported
by z. -/
def Represents (x : G) (z : AbsGal F) (k : K) : Prop :=
  ∃ a, p a = p (r z) ∧ MulAut.conj a x = i k

open PNT

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace.MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
variable [Finite A]

/-- Labels choose connected representatives (at good primes, arbitrary elsewhere). -/
def Labels (s : Set (FinPlace F)) (x : FinPlace F → G)
    (lab : ∀ v, Posts f v → K) : Prop :=
  ∀ v ∈ s, ∀ z, Represents i p r (x v) z (lab v (post f v z))

/-- Well-definedness and equidistribution on connected classes. -/
structure HaarResult (f : ClosureHom F E) (S : Size (FinPlace F)) (s : Set (FinPlace F))
    (x : FinPlace F → G) : Prop where
  exists_labels : ∃ lab : ∀ v, Posts f v → K, Labels i p r s x lab
  unique : ∀ v ∈ s, ∀ y z l k, post f v y = post f v z →
    Represents i p r (x v) y l → Represents i p r (x v) z k → Kin l k
  law : ∀ lab : ∀ v, Posts f v → K, Labels i p r s x lab → PlaceLaw S s lab

open MulAut (conj)

theorem Moments.haar {S : Size (FinPlace F)} {s} {k : FinPlace F → K}
    {x : FinPlace F → G} (m : Moments S s k)
    (hq : Function.Surjective (p.comp i)) (hr : Function.Surjective (p.comp r))
    (hk : ∀ g, p (i g) = 1 → g ∈ connectedComponent (1 : K))
    (hc : ∀ l k h, p h = 1 → conj h (i l) = i k → Kin l k)
    (hf : f.range = (p.comp r).ker)
    (stable : ∀ v ∈ s, ∀ t, conj (r (v.loc.galMap t)) (x v) = x v)
    (cg : ∀ v ∈ s, IsConj (x v) (i (k v))) :
    HaarResult i p r f S s x := by
  have some v (hv : v ∈ s) (z) : ∃ l, IsConj (k v) l ∧ Represents i p r (x v) z l := by
    obtain ⟨a, (ha : MulAut.conj a _ = _)⟩ := isConj_iff.mp (cg v hv)
    obtain ⟨g, (hg : p (i _) = _)⟩ := hq (p (r z) * (p a)⁻¹)
    refine ⟨_, isConj_iff.mpr ⟨g, rfl⟩, i g * a, ?_, ?_⟩
    · rw [map_mul, hg, inv_mul_cancel_right]
    · rw [map_mul, MulAut.mul_apply, ha, MulAut.conj_apply, map_mul, map_mul, map_inv]
  have carry v (hv : v ∈ s) {y z l} (e : post f v y = post f v z)
      (ny : Represents i p r (x v) y l) : Represents i p r (x v) z l := by
    obtain ⟨t, h, hh, rfl⟩ := post_eq_iff.mp e.symm
    obtain ⟨a, ha, ea⟩ := ny
    refine ⟨a * r (v.loc.galMap t), ?_, ?_⟩
    · rw [hf] at hh
      simp only [map_mul, ha, show p (r h) = 1 from hh, one_mul]
    · rw [map_mul, MulAut.mul_apply, stable v hv, ea]
  have unique v {y l t} (ny : Represents i p r (x v) y l) (nt : Represents i p r (x v) y t) :
      Kin l t := by
    obtain ⟨a, ha, ea⟩ := ny
    obtain ⟨b, hb, eb⟩ := nt
    refine hc l t (b * a⁻¹) (by simp [ha, hb]) ?_
    rw [← ea, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, eb]
  constructor
  · classical
    choose z hz using post_onto f
    refine ⟨fun v j => if h : v ∈ s then (some v h (z v j)).choose else 1, ?_⟩
    intro v hv y
    dsimp only
    rw [dite_eq_left hv]
    exact carry v hv (hz ..) (some v hv _).choose_spec.2
  · intro v hv y z l t e ny nt
    exact unique v (carry v hv e ny) nt
  intro lab labok
  refine m.place _ hq hk ?_ ?_
  · intro v hv j
    obtain ⟨z, rfl⟩ := post_onto f v j
    obtain ⟨l, hl, nl⟩ := some v hv z
    obtain ⟨g, _, he⟩ := unique v nl (labok v hv z)
    exact hl.trans (isConj_iff.mpr ⟨g, he⟩)
  intro v hv g
  obtain ⟨t, (ht : p (r _) = _)⟩ := hr (p (i g))
  obtain ⟨e, he⟩ := post_move (f := f) (by rw [hf]; infer_instance) v t
  refine ⟨e, fun j => ?_⟩
  obtain ⟨z, rfl⟩ := post_onto f v j
  rw [← he]
  refine unique v ?_ (labok v hv (t*z))
  obtain ⟨a, ha, ea⟩ := labok v hv z
  refine ⟨i g * a, by simp [ha, ht], ?_⟩
  rw [map_mul, MulAut.mul_apply, ea, MulAut.conj_apply, map_mul, map_mul, map_inv]
