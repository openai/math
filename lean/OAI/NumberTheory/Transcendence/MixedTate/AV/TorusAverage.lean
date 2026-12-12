module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.NumberTheory.Transcendence.MixedTate.AV.AffineTorsor
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof

/-!
# Splitting by averaging

Split extensions of a split torus by a vector group via Laurent-polynomial
averaging.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.AGp
namespace TorusAverage

open AddMonoidAlgebra

variable {ι κ : Type}
  {R R' : Type} [CommRing R] [CommRing R']

abbrev Laurent (ι R : Type) [CommRing R] :=
  AddMonoidAlgebra R (FreeAbelianGroup ι)

abbrev incl (ι R : Type) [CommRing R] : R →+* Laurent ι R := singleZeroRingHom

def letter (R : Type) [CommRing R] (i : ι) : (Laurent ι R)ˣ :=
  (of R _).toHomUnits (.ofAdd (FreeAbelianGroup.of i))

lemma exists_rotate (φ : R →+* R') (t : ι → Additive R'ˣ) :
    ∃ ψ : Laurent ι R →+* Laurent ι R',
      ψ.comp (incl _ _) = (incl _ _).comp φ ∧
      (∀ i : ι, ψ (letter R i) = (letter R' i : Laurent ι R') * incl ι R' (t i).toMul) ∧
      ∀ p, (ψ p).coeff 0 = φ (p.coeff 0) := by
  let g := FreeAbelianGroup.lift t
  let f : Multiplicative (FreeAbelianGroup ι) →* Laurent ι R' :=
    { toFun := fun m => single m.toAdd (g m.toAdd).toMul
      map_one' := by simp; rfl
      map_mul' := by intro a b; simp [single_mul_single] }
  let ψ := liftNCRingHom ((incl _ _).comp φ) f (fun _ _ => Commute.all _ _)
  have h (m) (a) : ψ (single m a) = single m (φ a * (g m).toMul) := by
    simp [ψ, f, single_mul_single, incl]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · ext a : 1
    simp [incl, h]
  · intro i
    change ψ (single _ _) = single _ _ * single _ _
    rw [h, single_mul_single, add_zero]; simp [g]
  · classical
    intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp,hq]
    | single m r =>
      rw [h]
      by_cases hm : m = 0 <;> simp [hm]

variable {S : Scheme.{0}} {s : S.pt R} {s' : S.pt R'} {T : AGp S} {E : T.VecExt}

structure Section (E : T.VecExt) where
  σ : T.alg ⟶ E.total.alg
  law : σ ≫ E.p.alg = 𝟙 _

variable (L : Section E)

def lift (y : T.pt s) := E.total.run L.σ (T.rawEquiv _ y)

lemma map_lift (φ : R →+* R') (e : s.map φ = s') (y : T.pt s) :
    E.total.map φ e (lift L y) = lift L (T.map φ e y) :=
  (run_transferPt ..).symm

lemma p_lift (y : T.pt s) : E.p.pt s (lift L y) = y := by
  rw [lift, ← run_comp_alg, L.law]
  simp

lemma ex_delta (y : T.pt s) (x : E.total.pt s) :
    ∃ d, E.i.pt s d = lift L y + x - lift L (y + E.p.pt s x) :=
  (E.seq.exact s _).mp (by rw [map_sub, map_add, p_lift, p_lift, sub_self])

def δ (y : T.pt s) (x : E.total.pt s) := (ex_delta L y x).choose

lemma i_delta (y : T.pt s) (x : E.total.pt s) :
    E.i.pt s (δ L y x) = lift L y + x - lift L (y + E.p.pt s x) :=
  (ex_delta L y x).choose_spec

lemma map_delta (φ : R →+* R') (e : s.map φ = s')
    (y : T.pt s) (x : E.total.pt s) :
    E.ker.map φ e (δ L y x) = δ L (T.map φ e y) (E.total.map φ e x) := by
  apply E.seq.inj
  rw [Hom.naturality, i_delta, i_delta, map_sub, map_add, map_lift, map_lift, map_add,
    Hom.naturality]

lemma delta_add (y : T.pt s) (x z : E.total.pt s) :
    δ L y (x+z) = δ L y x + δ L (y + E.p.pt s x) z := by
  apply E.seq.inj
  rw [map_add, i_delta, i_delta, i_delta, map_add, ← add_assoc y]
  abel

lemma delta_i (y : T.pt s) (x : E.ker.pt s) :
    δ L y (E.i.pt s x) = x := by
  apply E.seq.inj
  rw [i_delta, E.seq.zero_pt, add_zero]; abel

variable (c : T.TorusCoords ι) (d : E.ker.VectorCoords κ)

def generic (s : S.pt R) : T.pt (s.map (incl ι R)) :=
  (c.pt _).symm (fun i => .ofMul (letter R i))

lemma val_generic (i : ι) : c.val (generic c s) i = letter R i := by
  simp [TorusCoords.val, generic]

def avg (x : E.total.pt s) (i : κ) : R :=
  (d.val (δ L (generic c s) (E.total.map _ rfl x)) i).coeff 0

lemma avg_rotate (φ : R →+* R') (e : s.map φ = s')
    (x : E.total.pt s) (i : κ) (z : T.pt s') :
    φ (avg L c d x i) =
      (d.val (δ L (generic c s' + T.map _ rfl z)
        (E.total.map _ rfl (E.total.map φ e x))) i).coeff 0 := by
  obtain ⟨ψ,h,h1,h0⟩ := exists_rotate φ (c.pt _ z)
  have he : (s.map (incl _ _)).map ψ = s'.map (incl _ _) := by
    rw [Scheme.pt.map_map, h, ← Scheme.pt.map_map, e]
  have ht : T.map ψ he (generic c s) = generic c s' + T.map _ rfl z :=
    c.ext_pt fun j => by rw [c.val_add,c.val_map,c.val_map,val_generic,val_generic,h1]; rfl
  have hx : E.total.map ψ he (E.total.map _ rfl x) =
      E.total.map _ rfl (E.total.map φ e x) := by
    rw [map_map, map_map]; congr
  rw [avg, ← h0, ← d.val_map ψ he, map_delta, ht, hx]

lemma avg_add (x z : E.total.pt s) :
    avg L c d (x+z) = avg L c d x + avg L c d z := by
  funext i
  have h := avg_rotate L c d (.id _) s.map_id z i (E.p.pt _ x)
  rw [map_id, RingHom.id_apply] at h
  rw [Pi.add_apply, h, avg, avg, map_add, delta_add, Hom.naturality, d.val_add]
  simp

lemma avg_i (x : E.ker.pt s) :
    avg L c d (E.i.pt s x) = d.pt s x := by
  funext i
  rw [avg, ← Hom.naturality, delta_i, d.val_map]
  simp [incl, VectorCoords.val]

def retraction : E.total ⟶ E.ker where
  pt s := (d.pt s).symm.toAddMonoidHom.comp (.mk' _ (avg_add L c d))
  naturality φ e x := d.ext_pt fun i => by
    rw [d.val_map]
    simpa [VectorCoords.val,avg] using (avg_rotate L c d φ e x i 0).symm

lemma i_retraction : E.i ≫ retraction L c d = 𝟙 _ :=
  Hom.ext fun s x => (d.pt s).injective (by simp [retraction,avg_i])

end TorusAverage

/-- Vector extensions of split tori split over noetherian affine bases. -/
public theorem VecExt.split_torus {S : Scheme.{0}} [IsAffine S] [IsLocallyNoetherian S]
    {T : AGp S} (E : T.VecExt) (h : T.IsTorus) :
    ∃ r : E.total ⟶ E.ker, E.i ≫ r = 𝟙 _ := by
  have := h.goodAffine.affine
  obtain ⟨σ,hσ⟩ := E.exists_lift_affine (𝟙 _)
  obtain ⟨_,_,⟨c⟩⟩ := h
  obtain ⟨_,_,⟨d⟩⟩ := E.vector
  exact ⟨_, TorusAverage.i_retraction ⟨σ,hσ⟩ c d⟩

end OAI.NumberTheory.Transcendence.AGp
