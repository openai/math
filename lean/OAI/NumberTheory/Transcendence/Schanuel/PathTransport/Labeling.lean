module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Sheets
public import OAI.NumberTheory.Transcendence.Curves.Paths.Sheets

/-!
# Equivariant labeling of a finite cover

Expand a path ending at `e` modulo `2^b`, relative to the marking at `e`.
The left multiplication matrix on the truncated word module compares paths
from `d` to `1` and from `d` to `e`. Conjugation and monodromy on the cover
give compatibility with Galois action and transport along short segments.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Curves Series Holonomy Matrix

namespace CoverLabeling

variable {p : Pole} {n b : ℕ} {ι : Type} {σ : Gal(ℂ/ℚ)}

abbrev Sheet (p : Pole) (n b : ℕ) := p.line.PathSheet p.oneQ Bool n (2^b)

variable (S : Sheet p n b) {d d' e e' : Dot p}

abbrev F (e : Dot p) := S.E.Fiber (algebraMap ℚ ℂ) e.z

def tag (e : Dot p) (x : F S e) : magnusImage (Bits b) Bool n :=
  S.label p.basis e.pt ((S.E.fiberOfSol e.pt).symm x)

/-- Label matrix adjusted for the endpoint marking. -/
def mat (e : Dot p) (x : F S e) : GL (W n) (Bits b) :=
  (gauge n _ 1 e)⁻¹ * labelGL (tag S e x)

theorem mat_gauge (d e : Dot p) (x : F S e) :
    gauge n _ d e * mat S e x = labelGL (tag S e x) * gauge n _ d 1 := by
  rw [mat, ← _root_.mul_assoc]
  have h : gauge n (Bits b) d e * (gauge n _ 1 e)⁻¹ = gauge n _ d 1 := by
    simp [Holonomy.gauge, ← map_inv, ← map_mul, Prod.mk_mul_mk, Dot.marking_one]
  rw [h, Holonomy.gauge]
  apply Units.ext
  simp only [Units.val_mul, switch_val, Dot.marking_one, labelGL_val]
  simpa using (leftMatrix_comm _ _).symm.eq

theorem mat_twist (e : Dot p) (g) (x : F S e) :
    mat S (e.twist g) x =
      (GeneralLinearGroup.map (Int.castRingHom _) (rho1 n 1 g))⁻¹ * mat S e x := by
  have h := gauge_twist n (Bits b) 1 e 1 g
  rw [Dot.twist_one] at h
  erw [mat, h, _root_.mul_inv_rev, _root_.mul_assoc]
  rfl

/-! ## Arithmetic transport -/

abbrev barGal (n b : ℕ) (σ : Gal(ℂ/ℚ)) (d e d' e' : Dot p) :
    GL (W n) (Bits b) :=
  GeneralLinearGroup.map (ZHat.mod (2^b))
    (p.basis.galMatrix n p.basis d.pt e.pt d'.pt e'.pt σ)

abbrev red (b : ℕ) {α : Type} [Fintype α] [DecidableEq α] :
    GL α ℤ_[2] →* GL α (Bits b) :=
  GeneralLinearGroup.map (PadicInt.toZModPow b)

theorem red_toTwo (g : GL (W n) ZHat) :
    red b (GeneralLinearGroup.map toTwo g) =
      GeneralLinearGroup.map (ZHat.mod (2^b)) g := by
  apply Units.ext
  ext i j
  exact (ZHat.mod_prime_pow Kummer.two b _).symm

theorem red_gal1 :
    red b (gal1 n σ d e d' e') =
      (gauge n _ d' e')⁻¹ * barGal n b σ d e d' e' * gauge n _ d e := by
  rw [gal1, map_mul, map_mul, map_inv, red_toTwo, red, map_gauge, map_gauge]

section
variable [ProGalois]

theorem tag_gal (hd : Dot.Rel σ d d') (he : Dot.Rel σ e e')
    {x : F S e} {x' : F S e'} (hx : Sol.Conj σ x.val x'.val) :
    barGal n b σ d e d' e' * labelGL (tag S e x) =
      labelGL (tag S e' x') * barGal n b σ d 1 d' 1 := by
  obtain ⟨q,hq⟩ := p.basis.proLabel_surjective
    (x := (1 : Dot p).pt) (y := e.pt) (tag S e x)
  obtain ⟨q', h⟩ : ∃ q' : ProPath (1 : Dot p).pt e'.pt, ProPath.GalRel σ q q' :=
    ⟨_,ProPath.galRel σ (Dot.Rel.one σ).conj he.conj q⟩
  have htag : (tag S e' x').val.coeff =
      (barGal n b σ 1 e 1 e').val *ᵥ (tag S e x).val.coeff :=
    S.label_conj _ _ hx
  have hq' : p.basis.proLabel _ _ q' = tag S e' x' := by
    apply Subtype.ext
    apply coeff_injective
    rw [htag, ← hq]
    exact (p.basis.mod_galMatrix_proBetti _ p.basis (2^b) h).symm
  rw [← hq, ← hq']
  exact p.basis.mod_galMatrix_transport _ p.basis _ hd.conj h

theorem mat_gal (hd : Dot.Rel σ d d') (he : Dot.Rel σ e e')
    {x : F S e} {x' : F S e'} (hx : Sol.Conj σ x.val x'.val) :
    red b (gal1 n σ d e d' e') * mat S e x =
      mat S e' x' * red b (gal1 n σ d 1 d' 1) := by
  rw [red_gal1, red_gal1]
  apply mul_left_cancel (a := gauge n _ d' e')
  rw [_root_.mul_assoc _ _ (mat S e x), mat_gauge, _root_.mul_assoc, mul_inv_cancel_left,
    ← _root_.mul_assoc _ _ (gauge n _ d 1), tag_gal S hd he hx,
    ← _root_.mul_assoc _ (mat S e' x'), mat_gauge]
  simp [_root_.mul_assoc]

end

/-! ## Short segment transport -/

abbrev point (e : Dot p) : Meromorphic.Base p.line := ⟨e.z, mem_base e⟩

abbrev route (d e : Dot p) : πpath (point d) (point e) :=
  (d.link e).map (p.line.solEquiv (algebraMap ℚ ℂ) : C(p.C, Meromorphic.Base p.line))

theorem direct_eq_route {w} (h : d.Sees w) :
    direct (point d) (point (d.go w)) = route d (d.go w) := by
  have ht : segment ℝ (point d).val (point (d.go w)).val ⊆ Meromorphic.Base p.line := by
    change segment ℝ d.z (d.go w).z ⊆ _
    rw [Dot.z_go h]
    exact fun v hv => (base_iff v).mpr (h hv)
  rw [direct_eq ht, segPath, route, ← Dot.proj_path (.mk (Dot.flight h))]
  apply congrArg Path.Homotopic.Quotient.mk
  ext t : 2
  apply Subtype.ext
  change Path.segment d.z (d.go w).z t = (d.fly w t).z
  rw [Dot.z_go h, Dot.z_fly h]

theorem tag_route (d e : Dot p) (x : F S d) :
    tag S e (S.E.monodromy (route d e) x) =
      p.basis.bettiLabel _ _ (d.link e) * tag S d x := by
  rw [tag, tag, ← PathBasis.proLabel_of, ← S.label_tr]
  apply congrArg (S.label _ _)
  apply (S.E.fiberOfSol e.pt).injective
  erw [Equiv.apply_symm_apply, S.E.fiberOfSol_tr, Equiv.apply_symm_apply, ProPath.map_of,
    Cover.proMonodromy_of]
  rfl

theorem gauge_origin (d : Dot p) :
    gauge n (Bits b) 1 d = labelGL (p.basis.bettiLabel _ _ d.path) := by
  apply Units.ext
  simp [Holonomy.gauge, Dot.marking_one, switch_val, labelGL_val]
  rfl

theorem mat_route (d e : Dot p) (x : F S d) :
    mat S e (S.E.monodromy (route d e) x) = mat S d x := by
  rw [mat, tag_route, map_mul, gauge_origin, mat, gauge_origin]
  rw [show e.path = d.path.trans (d.link e) by simp [Dot.link],
    PathBasis.bettiLabel_trans, map_mul, _root_.mul_inv_rev,
    _root_.mul_assoc, inv_mul_cancel_left]

theorem mat_move {w} (h : d.Sees w) (x : F S (d.go w)) :
    mat S (d.go w) x =
      mat S d ((S.E.monodromy (direct (point d) (point (d.go w)))).symm x) := by
  rw [direct_eq_route h, ← mat_route S d (d.go w), Equiv.apply_symm_apply]

/-! ## Incorporation in the label pair -/

section
variable [Fintype ι] [DecidableEq ι] (L : Type)

/-- Repeated dual action in the main register of the pair. -/
def act : (ι → GL (W n) (Bits b)) →* Equiv.Perm (RegisterPair b L (Ix n ι)) :=
  innerPerm.comp ((replicated L).comp (ComplexDigits.dual.comp tensorFamily))

theorem galPair_eq (σ : Gal(ℂ/ℚ)) (s s' : Holonomy.Site p ι) :
    galPair n b L σ s s' =
      act L (fun j => red b (gal1 n σ (s (j,false)) (s (j,true))
        (s' (j,false)) (s' (j,true)))) := by
  simp only [galPair, galPerm, galBase, ComplexDigits.pDual, gal_eq_tensorFamily, MonoidHom.comp_apply, map_tensorFamily]
  rfl

theorem pairPerm_eq (i : ι) (g : Loop p) :
    pairPerm n b L i g = act L (fun j => if j = i then
      (GeneralLinearGroup.map (Int.castRingHom _) (rho1 n 1 g))⁻¹ else 1) := by
  simp only [pairPerm, hitBase, ComplexDigits.iDual, rho_apply, MonoidHom.comp_apply, map_tensorFamily,
    act, ← map_inv]
  congr 4
  funext j
  by_cases h : j = i
  · subst j
    simp [hit_apply]
  · rw [Pi.inv_apply, hit_apply, hit_apply, ite_eq_right, ite_eq_right, rho1_one, map_one,
      inv_one, ite_eq_right h] <;> simp [h]

end

def packet : Marker p n b where
  cover := S.E
  labels L i d x := act L (fun j => if j = i then mat S d x else 1)

theorem sound [ProGalois] : (packet S).Sound where
  pos := by
    change 0 < S.E.deg
    rw [S.deg_eq p.basis]
    exact Nat.card_pos
  budget := by
    obtain ⟨T,ht,hT,hdeg⟩ := S.split
    exact ⟨T.deg, Or.inl ⟨T,hT,ht,rfl⟩, hdeg⟩
  move L i d w hw := by
    have hz : (point (d.go w)).val = w := Dot.z_go hw
    conv_rhs => rw [← hz, Meromorphic.Point.move_coe]
    apply congrArg (Meromorphic.Point.mk _)
    funext x
    exact congrArg (fun m => act L (fun j => if j = i then m else 1)) (mat_move S hw x)
  twist L i d g := by
    apply congrArg (Meromorphic.Point.mk _)
    funext x
    simp only [packet, Marker.mark, pairPerm_eq, ← map_mul]
    apply congrArg (act L)
    funext j
    rw [Pi.mul_apply]
    split
    · exact mat_twist S d g x
    · rw [one_mul]
  gal L i σ s s' h x x' hx := by
    simp only [galPair_eq, packet, ← map_mul]
    apply congrArg (act L)
    funext j
    by_cases hji : j = i
    · subst j
      simpa [resets] using mat_gal S (h (i,false)) (h (i,true)) hx
    · simp [hji, resets]

end CoverLabeling

public theorem HasMarkedCover.of_estimates [ProGalois] [Curves.Line.PathSheets] : HasMarkedCover where
  exists_sound p n b := by
    obtain ⟨S⟩ := Curves.Line.PathSheets.nonempty p.basis p.oneQ n (2^b)
    exact ⟨CoverLabeling.packet S, CoverLabeling.sound S⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
