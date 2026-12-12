module

public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.LandsIn
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-!
# Étale transport matrices in Betti bases

`X.etTrans p σ b b'`, for two embeddings into ℂ with algebraic image,
gives Galois transport between the geometric fibers.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Module Matrix

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate

namespace Along

variable {S T : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ}
  {X : Cell (SFT S)} {Y : Cell (SFT T)} {u : T ⟶ S}

/-- Lift Betti classes to étale classes. For use when T is Spec
of an algebraically closed field. -/
def etLift (f : Along Y X u) (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt t = s) :
    X.HB s ℚ i →ₛₗ[algebraMap ℚ ℚ_[p]] Y.ET p i :=
  let g := Y.BET t p i ∘ₗ f.pullB ℚ i h
  { g with
    map_smul' := fun a x => by
      change g (a • x) = _
      rw [map_smul]
      exact (IsScalarTower.algebraMap_smul ℚ_[p] a _).symm }

lemma etLift_apply (f : Along Y X u) (p : ℕ) [Fact p.Prime] (i : ℤ)
    (h : u.pt t = s) (x) :
    f.etLift p i h x = Y.BET t p i (f.pullB ℚ i h x) := rfl

lemma IsCart.isBC_etLift [ArtinKit] {L : Type} [Field L] [IsAlgClosed L]
    {t : (Sp L).pt ℂ} {Y : Cell (SchFT L)} {u : Sp L ⟶ S} {f : Along Y X u}
    (hf : f.IsCart) (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt t = s) :
    IsBC (algebraMap ℚ ℚ_[p]) (f.etLift p i h) :=
  (Y.isBaseChange_BET t p i).isBC.comp
    ((IsBC.iff_bijective_id _).mpr (hf.bijective_pullB ℚ i h))

end Along

variable {k : Type} [Field k] (X : Cell (SchFT k)) {s t u : k →+* ℂ}

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.LandsIn.pt_lift {K : IntermediateField ℚ ℂ}
    (hs : LandsIn s K) :
    (Sp.map hs.lift).pt (Sp.pt (algebraMap K ℂ)) = Sp.pt s := by
  rw [Sp.map_pt, Sp.toRingHom_pt, hs.comp_lift]

/-- Lift Betti classes to étale classes on the geometric fiber over qbar. -/
abbrev geomEtLift (hs : LandsIn s qbar) (p : ℕ) [Fact p.Prime] (i : ℤ) :=
  (X.bc (Sp.map hs.lift)).etLift p i hs.pt_lift

lemma isBC_geomEtLift [ArtinKit] (hs : LandsIn s qbar) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    IsBC (algebraMap ℚ ℚ_[p]) (X.geomEtLift hs p i) :=
  (X.isCart_bc _).isBC_etLift ..

variable {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

open Classical in
/-- Matrix of Galois transport in Betti bases. Use when s, t land
in qbar and σ takes s to t. -/
def etTrans (p : ℕ) [Fact p.Prime] (σ : GQ)
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) : GL n ℚ_[p] :=
  if hs : LandsIn s qbar then
    if ht : LandsIn t qbar then
      if h : ∀ a, σ (hs.lift a) = ht.lift a then
        glBetween ℚ_[p]
          (fun j => (X.geomAlong σ h).pullET p i (X.geomEtLift hs p i (b j)))
          (fun j => X.geomEtLift ht p i (b' j))
      else 1
    else 1
  else 1

attribute [irreducible] etTrans

variable [ArtinKit] (p : ℕ) [Fact p.Prime]
variable (hs : LandsIn s qbar) (ht : LandsIn t qbar) (hu : LandsIn u qbar)

lemma expresses_etTrans {σ : GQ} (h : ∀ a, σ (hs.lift a) = ht.lift a)
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) :
    Expresses (X.etTrans p σ b b').val
      (fun j => (X.geomAlong σ h).pullET p i (X.geomEtLift hs p i (b j)))
      (fun j => X.geomEtLift ht p i (b' j)) := by
  rw [etTrans, dite_eq_left hs, dite_eq_left ht, dite_eq_left h]
  apply FormsBasis.expresses
  · have : IsIso (Sp.map σ.toAlgHom.toRingHom) :=
      ⟨Sp.map (σ⁻¹).toAlgHom.toRingHom,
        by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.apply_symm_apply),
        by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.symm_apply_apply)⟩
    exact (b.formsBasis.map_bc (X.isBC_geomEtLift hs p i)).map_bc
      ((IsBC.iff_bijective_id _).mpr ((X.isCart_geomAlong σ h).bijective_pullET p i))
  · exact b'.formsBasis.map_bc (X.isBC_geomEtLift ht p i)

set_option maxHeartbeats 1000000 in
include hs in
lemma etTrans_one (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) :
    X.etTrans p 1 b b = 1 := by
  let f := X.geomAlong 1 (s := hs.lift) (t := hs.lift) (fun _ => rfl)
  let A := X.bch (Sp.map hs.lift)
  have g := congrArg (fun a : Along A A (𝟙 _) => a.pullEtTower p i) (X.geomAlong_one (s := hs.lift))
  have e : (f.pullEtTower p i).rat = LinearMap.id :=
    (congrArg Deep.ATower.Hom.rat
      ((Along.pullEtTower_cast p i f Sp.map_id).symm.trans (g.trans (Along.pullEtTower_id p i)))).trans
      Deep.ATower.Hom.id_rat
  have h : Expresses (X.etTrans p 1 b b).val
      (fun j => (f.pullEtTower p i).rat (X.geomEtLift hs p i (b j)))
      (fun j => X.geomEtLift hs p i (b j)) :=
    X.expresses_etTrans p hs hs (σ := 1) (fun _ => rfl) b b
  rw [e] at h
  exact Units.ext (h.unique (.one _) (b.formsBasis.map_bc (X.isBC_geomEtLift ..)).linearIndependent)

lemma etTrans_mul {σ τ : GQ}
    (h : ∀ a, τ (hs.lift a) = ht.lift a)
    (h' : ∀ a, σ (ht.lift a) = hu.lift a)
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ i))
    (b'' : Basis n ℚ (X.HB (Sp.pt u) ℚ i)) :
    X.etTrans p (σ * τ) b b'' = X.etTrans p σ b' b'' * X.etTrans p τ b b' := by
  have e := X.expresses_etTrans p hs hu (σ := σ * τ)
    (fun a => (congrArg σ (h a)).trans (h' a)) b b''
  erw [X.geomAlong_mul σ h' τ h, Along.pullET, Along.pullEtTower_comp',
    Deep.ATower.Hom.comp_rat] at e
  exact Units.ext (e.unique
    (((X.expresses_etTrans p hs ht h b b').map ((X.geomAlong σ h').pullET p i)).trans
      (X.expresses_etTrans p ht hu h' b' b''))
    (b''.formsBasis.map_bc (X.isBC_geomEtLift hu p i)).linearIndependent)

end OAI.NumberTheory.Transcendence.Cell
