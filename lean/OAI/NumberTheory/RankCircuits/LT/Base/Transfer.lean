module
public import Mathlib.RingTheory.Norm.Transitivity
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (f : K →+* L)

def lifts (a : Emb K) : Finset (Emb L) := Finset.univ.filter (fun b => b.comp f = a)

omit [NumberField K] in
@[simp] lemma mem_lifts (a : Emb K) (b : Emb L) : b ∈ lifts f a ↔ b.comp f = a := by
  simp [lifts]

def normMap : L →* K :=
  letI := f.toAlgebra
  Algebra.norm K

lemma normMap_emb (a : Emb K) (x : L) : a (normMap f x) = ∏ b ∈ lifts f a, b x := by
  let := f.toAlgebra
  let := a.hom.toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  change algebraMap K QB (Algebra.norm K x) = _
  rw [Algebra.norm_eq_prod_embeddings]
  refine Finset.prod_bij' (fun b _ => b.toRingHom) (fun b hb =>
    { b.hom with commutes' := DFunLike.congr_fun ((mem_lifts _ _ _).mp hb) })
    (fun b _ => (mem_lifts _ _ _).mpr (Emb.ext b.commutes))
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

namespace B

def normMap (r : Row) (f : K →+* L) : B L r →* B K r where
  toFun x := mk (fun a => ∏ b ∈ lifts f a, x b) (by
    intro g a
    rw [map_prod]
    symm
    refine Finset.prod_bij' (fun b _ => airLoc r g • b) (fun b _ => (airLoc r g)⁻¹ • b)
      ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp) (fun b _ => (x.equiv g b).symm)
    all_goals simp only [mem_lifts, Emb.smul_comp]; intro b e; simp [e])
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Finset.prod_mul_distrib]

lemma normMap_apply (x : B L r) (a : Emb K) :
    normMap r f x a = ∏ b ∈ lifts f a, x b := mk_apply ..

@[simp] lemma normMap_diag (r : Row) (x : L) :
    normMap r f (diag r x) = diag r (LT.normMap f x) := by
  ext; simp [normMap_apply, normMap_emb]

lemma normMap_int {x : B L r} (hx : x ∈ int L r) : normMap r f x ∈ int K r := by
  cases r
  · simp
  rw [mem_int, norm_le_iff] at *
  intro a
  rw [normMap_apply, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hx _)

lemma normMap_mass (x : B L r) : (normMap r f x).mass = x.mass := by
  simp only [mass, normMap_apply, norm_prod, lifts]
  exact Finset.prod_fiberwise _ (Emb.comp · f) _

@[fun_prop] lemma continuous_normMap (r : Row) (f : K →+* L) :
    Continuous (normMap r f) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_spot.mpr fun v =>
    v.embed_isometry.isEmbedding.tendsto_nhds_iff.mpr ?_
  simp only [Function.comp_def, Spot.embed_read, normMap_apply]
  exact (show Continuous (fun x : B L r => ∏ b ∈ lifts f v.rep, x b) by fun_prop).tendsto x

end B

namespace Ade

def normMap : Ade L →* Ade K where
  toFun x := mk (fun r => B.normMap r f (x r)) (x.late.mono fun _ => B.normMap_int f)
  map_one' := by ext r : 1; simp
  map_mul' _ _ := by ext r : 1; simp

@[simp] lemma normMap_apply (x : Ade L) (r : Row) :
    normMap f x r = B.normMap r f (x r) := mk_apply ..

@[simp] lemma normMap_diag (x : L) : normMap f (diag x) = diag (LT.normMap f x) := ext (by simp)

@[simp] lemma normMap_post (x : B L r) : normMap f (post r x) = post r (B.normMap r f x) := by
  ext q : 1
  by_cases e : q = r
  · subst q; simp
  simp [post_apply_of_ne e]

@[fun_prop] lemma continuous_normMap : Continuous (normMap f) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto.mpr ?_
  simp only [normMap_apply]
  obtain ⟨h,hf⟩ := tendsto.mp (tendsto_id (x:=𝓝 x))
  exact ⟨fun r => ((B.continuous_normMap r f).tendsto _).comp (h r),
    hf.mono fun _ => B.normMap_int f⟩

lemma normMap_mass (x : (Ade L)ˣ) : mass (Units.map (normMap f) x) = mass x := by
  simp [mass, B.normMap_mass]

end Ade


lemma B.mass_spots (x : B K r) : x.mass = ∏ v : Spot K r, v.mass (v.read x) := by
  unfold mass
  rw [← Finset.prod_fiberwise _ (Spot.of r)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Spot.mass, Spot.deg, ← Finset.prod_const]
  have : Finset.univ.filter (fun a => Spot.of r a = v) = v.fiber := by ext; simp
  rw [this]
  exact Finset.prod_congr rfl fun a ha => (Spot.norm_read ((Spot.mem_fiber _ _).mp ha) x).symm

lemma B.mass_post (v : Spot K r) (x : v.F) : (v.post x).mass = v.mass x := by
  rw [mass_spots, Finset.prod_eq_single v]
  · rw [Spot.read_post]
  · intro w _ h; simp [Spot.read_post_of_ne h, Spot.mass]
  · simp

variable {v : Spot K r} {w : Spot L r}

def Spot.normMap (f : K →+* L) (_ : w.under f = v) : w.F →* v.F :=
  v.read.toMonoidHom.comp ((B.normMap r f).comp w.post)

variable (h : w.under f = v)
include h

lemma Spot.normMap_apply (x : w.F) :
    normMap f h x = v.read (B.normMap r f (w.post x)) := by rfl

@[fun_prop] lemma Spot.continuous_normMap : Continuous (normMap f h) :=
  v.continuous_read.comp ((B.continuous_normMap r f).comp w.continuous_post)

lemma B.normMap_post (x : w.F) :
    normMap r f (w.post x) = v.post (Spot.normMap f h x) := by
  refine ext_spot fun u => ?_
  by_cases hu : u = v
  · subst u; simp [Spot.normMap_apply]
  rw [Spot.read_post_of_ne hu]
  apply u.embed.injective
  rw [map_one, Spot.embed_read, normMap_apply]
  refine Finset.prod_eq_one fun b hb => ?_
  have hw : Spot.of r b ≠ w := fun e => hu (by
    rw [← h, ← e, Spot.under_of, (mem_lifts _ _ _).mp hb, Spot.of_rep])
  rw [← Spot.lift_read (v:=Spot.of r b) rfl, Spot.read_post_of_ne hw, map_one]

lemma Spot.normMap_mass (x : w.F) : v.mass (normMap f h x) = w.mass x := by
  rw [← B.mass_post, ← B.normMap_post, B.normMap_mass, B.mass_post]

lemma Ade.normMap_spot (x : w.F) :
    normMap f (w.place.post x) = v.place.post (Spot.normMap f h x) := by
  exact (normMap_post f (w.post x)).trans (congrArg (post r) (B.normMap_post f h x))

omit h
namespace Flight

variable (t : Flight K L)

abbrev N : L →* K := normMap t.i
abbrev NU : Lˣ →* Kˣ := Units.map t.N
abbrev NB (r : Row) : B L r →* B K r := B.normMap r t.i
abbrev NBU (r : Row) := Units.map (t.NB r)
abbrev NA : Ade L →* Ade K := Ade.normMap t.i
abbrev NAU := Units.map t.NA
abbrev NSpot (h : w.under t.i = v) : w.F →* v.F := Spot.normMap t.i h
abbrev NSpotU (h : w.under t.i = v) := Units.map (t.NSpot h)
