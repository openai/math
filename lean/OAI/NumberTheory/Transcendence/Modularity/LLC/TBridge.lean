module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TGeneric
public import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.An.Conj
import OAI.NumberTheory.Transcendence.Deep.Artin.Conjugation
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Generic étale–Betti comparison

For `X` proper over ℤ. Finite-coefficient bijective tower map `ebOne`,
intertwining **negative** complex conjugation (since Tate twisted).
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Deep

namespace Betti

/-! Tower of singular cohomology. (Adapted from Et.tower.) -/

variable (U : Type) [TopologicalSpace U] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
  (p : ℕ) [Fact p.Prime] (i : ℤ)

abbrev tower : ATower.{0} p where
  X n := cohom (ZMod (p^n)) U i
  kill n x := by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^n)), ZMod.natCast_self, zero_smul]
  map h := (post U ((ATower.base p).map h)).H i
  map_self {n} x := by
    have e : (ATower.base p).map (le_refl n) = AddMonoidHom.id _ := AddMonoidHom.ext
      (ATower.map_self _)
    rw [e, post_id, Cx.Hom.id_H]; rfl
  map_map h g x := by
    have e : ((ATower.base p).map h).comp ((ATower.base p).map g) =
        (ATower.base p).map (h.trans g) := AddMonoidHom.ext (ATower.map_map _ h g)
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp, e]

lemma tower_map {m n} (h : m ≤ n) :
    (tower U p i).map h = (post U ((ATower.base p).map h)).H i := rfl

variable {U}

def pullTower (f : C(U, V)) : (tower V p i).Hom (tower U p i) where
  f n := (pullH (ZMod (p^n)) f i).toAddMonoidHom
  comm h x := Cx.Hom.H_square (post_pull ((ATower.base p).map h) f) i x

@[simp] lemma pullTower_f (f : C(U, V)) (n : ℕ) :
    (pullTower p i f).f n = (pullH (ZMod (p^n)) f i).toAddMonoidHom := rfl

@[simp] lemma pullTower_id : pullTower p i (ContinuousMap.id U) = ATower.Hom.id _ := by ext; simp

@[simp] lemma pullTower_comp (f : C(U, V)) (g : C(V, W)) :
    pullTower p i (g.comp f) = (pullTower p i f).comp (pullTower p i g) := by ext; simp

end Betti

namespace Modularity.LLC
open Arith Arith.Local

section
variable (X : Scheme.{0})

abbrev ptC {X Y : Scheme.{0}} (f : X ⟶ Y) : C(X.pt ℂ, Y.pt ℂ) :=
  ⟨_, f.continuous_pt⟩

abbrev conjC : C(X.pt ℂ, X.pt ℂ) :=
  ⟨_, Scheme.pt.continuous_conj⟩

namespace Fiber

def ptHomeo {R : Type} [CommRing R] (s : (Sp R).pt ℂ) :
    X.pt ℂ ≃ₜ (snd X R).An s where
  toFun x := ⟨point x s.toRingHom, by simp⟩
  invFun y := (fst X R).pt y.val
  left_inv _ := fst_point ..
  right_inv y := Subtype.ext <| by simpa only [y.prop] using point_fst_snd y.val
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [((isPullback X R).isEmbedding_pt).continuous_iff]
    simp only [Function.comp_def, fst_point, snd_point]
    exact continuous_id.prodMk continuous_const
  continuous_invFun := (fst X R).continuous_pt.comp continuous_subtype_val

end Fiber

open _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber

namespace EBSpan
abbrev s : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

abbrev an := (snd X qbar).An s
abbrev into : C(X.pt ℂ, an X) := ⟨_, (ptHomeo X s).continuous⟩
abbrev out : C(an X, X.pt ℂ) := ⟨_, (ptHomeo X s).symm.continuous⟩

abbrev ft [IsProper (snd X qbar)] : SchFT qbar :=
  have : IsSFT (snd X qbar) := .mk
  ⟨_, snd X qbar⟩

variable (p : Nat.Primes) [ArtinKit] [IsProper (snd X qbar)]

def mid : (etOne p X).Hom (Betti.tower (an X) p 1) where
  f _ := Arch.EB (snd X qbar) s _ 1
  comm h x := (Arch.EB_post (ft X) s ((ATower.base p).map h) x).symm

end EBSpan
end

open _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber

open EBSpan

variable [ArtinKit] (p : Nat.Primes)
variable (X : Scheme.{0})
variable [IsProper (snd X qbar)]

def ebOne : (etOne p X).Hom (Betti.tower (X.pt ℂ) p 1) :=
  (Betti.pullTower p 1 (into X)).comp (mid X p)

lemma ebOne_bijective (n : ℕ) : Function.Bijective ((ebOne p X).f n) :=
  (Betti.pullH_bijective _ (into X) (ptHomeo X s).isHomeomorph 1).comp
    (Arch.bijective_EB (ft X) s (_ ^ n) 1)

-- Compare pulls via into and out; reassociate at tower level.
private lemma along {Y : Scheme.{0}} [IsProper (snd Y qbar)]
    (g : Fiber X qbar ⟶ Fiber Y qbar) (c : C(X.pt ℂ, Y.pt ℂ))
    (h : (mid X p).comp (Et.pullTower p 1 g) =
      (Betti.pullTower p 1 ((into Y).comp (c.comp (out X)))).comp (mid Y p)) :
    (ebOne p X).comp (Et.pullTower p 1 g) =
      (Betti.pullTower p 1 c).comp (ebOne p Y) := by
  have k : ((into Y).comp (c.comp (out X))).comp (into X) = (into Y).comp c :=
    ContinuousMap.ext fun _ => congrArg (fun z => into Y (c z)) ((ptHomeo X s).symm_apply_apply _)
  change (Betti.pullTower p 1 (into X)).comp ((mid X p).comp (Et.pullTower p 1 g)) = _
  rw [h]
  change ((Betti.pullTower p 1 (into X)).comp (Betti.pullTower p 1 _)).comp _ = _
  rw [← Betti.pullTower_comp, k, Betti.pullTower_comp]
  rfl

variable {X} in
lemma ebOne_pull {Y : Scheme.{0}} [IsProper (snd Y qbar)] (f : X ⟶ Y) :
    (ebOne p X).comp (Et.pullTower p 1 (xmap qbar f)) =
      (Betti.pullTower p 1 (ptC f)).comp (ebOne p Y) := by
  apply along
  ext n x
  let c := (into Y).comp ((ptC f).comp (out X))
  refine Arch.EB_square (ft X) (ft Y) (xmap qbar f) c (fun z => ?_) x
  obtain ⟨y, rfl⟩ := (ptHomeo X s).surjective z
  change (xmap qbar f).pt (point y s.toRingHom) =
    point (f.pt ((fst X qbar).pt (point y s.toRingHom))) s.toRingHom
  rw [fst_point, xmap, map_point, RingHom.comp_id]

lemma ebOne_galQ :
    (ebOne p X).comp (Et.pullTower p 1 (galQ X conjQ)) =
      (Betti.pullTower p 1 (conjC X)).comp (ebOne p X) := by
  apply along
  ext n x
  let c := (into X).comp ((conjC X).comp (out X))
  refine Arch.EB_square_conj (ft X) (ft X) (galQ X conjQ) c (fun z => ?_) x
  obtain ⟨y, rfl⟩ := (ptHomeo X s).surjective z
  change ((galQ X conjQ).pt (point y s.toRingHom)).conj =
    point ((fst X qbar).pt (point y s.toRingHom)).conj s.toRingHom
  rw [fst_point, galQ, bmap, map_point, Scheme.pt.pt_id, Scheme.pt.conj,
    point_map, s, Sp.toRingHom_pt]
  congr 1
  exact RingHom.ext fun z => by simp

lemma ebOne_gal :
    (ebOne p X).comp (galOne p X conjQ) =
      -(Betti.pullTower p 1 (conjC X)).comp (ebOne p X) := by
  rw [galOne, cycQ_conjQ, ATower.Hom.comp_smul, ebOne_galQ]
  simp

open scoped CScalar

def ebOneC :
    (etOne p X).CX ≃ₗ[ℂ] (Betti.tower (X.pt ℂ) p 1).CX :=
  (ebOne p X).cxEquiv (ebOne_bijective p X)

lemma ebOneC_apply (x) : ebOneC p X x = (ebOne p X).cx x := rfl

variable {X} in
lemma ebOneC_pull {Y : Scheme.{0}} [IsProper (snd Y qbar)] (f : X ⟶ Y) (x) :
    ebOneC p X ((Et.pullTower p 1 (xmap qbar f)).cx x) =
      (Betti.pullTower p 1 (ptC f)).cx (ebOneC p Y x) := by
  simpa [ebOneC_apply] using congrArg (fun h => h.cx x) (ebOne_pull p f)

lemma ebOneC_gal (x) :
    ebOneC p X (galOneC p X conjQ x) =
      -(Betti.pullTower p 1 (conjC X)).cx (ebOneC p X x) := by
  simpa [ebOneC_apply, galOneC_def] using congrArg (fun h => h.cx x) (ebOne_gal p X)

end Modularity.LLC
end OAI.NumberTheory.Transcendence
