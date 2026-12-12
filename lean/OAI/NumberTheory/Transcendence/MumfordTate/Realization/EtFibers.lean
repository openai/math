module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-!
# Computing étale transport

Two equivalent pictures for the Galois action:

* two geometric fibers related by σ, using pullback;
* one geometric fiber taken with two archimedean places.

Formula for etTrans in both.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Module Matrix

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate

namespace Along

section

variable {S T V : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ} {v : V.pt ℂ}
  {X : Cell (SFT S)} {Y : Cell (SFT T)} {Z : Cell (SFT V)}
  {u : T ⟶ S} {a : V ⟶ T} {b : V ⟶ S}

/-- Composition on source side of cohomology. -/
lemma etLift_comp' (g : Along Z Y a) (f : Along Y X u) (e : a ≫ u = b)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (k : a.pt v = t) (h : u.pt t = s) (x) :
    (g.comp' f _ e).etLift p i (pt_comp' k h e) x =
      g.etLift p i k (f.pullB ℚ i h x) := by
  rw [etLift_apply, pullB_comp' _ _ k h]
  rfl

lemma etLift_id (p : ℕ) [Fact p.Prime] (i : ℤ) (x : X.HB s ℚ i) :
    (id X).etLift p i (Scheme.pt.pt_id s) x = X.BET s p i x := by
  rw [etLift_apply, pullB_id, LinearMap.id_apply]

lemma etLift_rcomp (g : Along Z Y a) {Y' : Cell (SFT T)} (f : Y ⟶ Y')
    (p : ℕ) [Fact p.Prime] (i : ℤ) (k : a.pt v = t) (x) :
    (g.rcomp f).etLift p i k x = g.etLift p i k (Cell.pullB t ℚ i f x) := by
  rw [etLift_apply, pullB_rcomp]
  rfl

end

variable [ArtinKit]
variable {S : Scheme.{0}} {s : S.pt ℂ} {X : Cell (SFT S)}
  {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  {t : (Sp K).pt ℂ} {v : (Sp L).pt ℂ}
  {Y : Cell (SchFT K)} {Z : Cell (SchFT L)}
  {u : Sp K ⟶ S} {a : Sp L ⟶ Sp K} {b : Sp L ⟶ S}

/-- Composition on target side of cohomology. -/
lemma pullET_etLift (g : Along Z Y a) (f : Along Y X u) (e : a ≫ u = b)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (k : a.pt v = t) (h : u.pt t = s) (x) :
    g.pullET p i (f.etLift p i h x) =
      (g.comp' f _ e).etLift p i (pt_comp' k h e) x := by
  rw [etLift_comp' g f e p i k h, etLift_apply, etLift_apply, BET_pullB]

lemma etLift_lcomp (f : Along Y X u) {Z : Cell (SchFT K)} (g : Z ⟶ Y)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (h : u.pt t = s) (x) :
    (f.lcomp g).etLift p i h x = pullETX (SFT.forget _) p i g (f.etLift p i h x) := by
  rw [etLift_apply, pullB_lcomp, Cell.BET_pullB]
  rfl

lemma shiftETX_etLift (f : Along Y X u)
    (p : ℕ) [Fact p.Prime] {d j i : ℤ} (e : d + j = i) (h : u.pt t = s) (x) :
    Y.shiftETX (SFT.forget _) p e ((f.shift d).etLift p i h x) =
      f.etLift p j h (X.shiftB s ℚ e x) := by
  rw [etLift_apply, ← BET_shiftB, shiftB_pullB]
  rfl

end Along

/-! ## qbar fibers -/

/-- Standard complex place at qbar. -/
abbrev qbarPt : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

/-- Complex place transported by σ (precompose by σ⁻¹). -/
def qbarPtAt (σ : GQ) : (Sp qbar).pt ℂ :=
  Sp.pt ((algebraMap qbar ℂ).comp (σ⁻¹).toRingHom)

lemma map_qbarPtAt (σ : GQ) :
    (Sp.map σ.toRingHom).pt (qbarPtAt σ) = qbarPt := by
  rw [Sp.map_pt, qbarPtAt, Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun x =>
    congrArg (algebraMap qbar ℂ) (σ.symm_apply_apply x))

private lemma lift_pt {k : Type} [Field k] {u : Sp qbar ⟶ Sp k} {t : k →+* ℂ}
    (h : u.pt qbarPt = Sp.pt t) :
    (algebraMap qbar ℂ).comp (Sp.pre u) = t := by
  rw [← Sp.map_pre u, Sp.map_pt, qbarPt, Sp.toRingHom_pt] at h
  exact Sp.ptEquiv.symm.injective h

private lemma lifts {k : Type} [Field k] {u : Sp qbar ⟶ Sp k} {s t : k →+* ℂ}
    {σ : GQ} (h : u.pt (qbarPtAt σ) = Sp.pt s) (h' : u.pt qbarPt = Sp.pt t) :
    ∃ (hs : LandsIn s qbar) (ht : LandsIn t qbar),
      Sp.map ht.lift = u ∧ ∀ x, σ (hs.lift x) = ht.lift x := by
  let v := (σ⁻¹).toRingHom.comp (Sp.pre u)
  have h₁ : (algebraMap qbar ℂ).comp v = s := by
    rw [← Sp.map_pre u, Sp.map_pt, qbarPtAt, Sp.toRingHom_pt] at h
    unfold v
    rw [← RingHom.comp_assoc]
    exact Sp.ptEquiv.symm.injective h
  have h₂ := lift_pt h'
  have hs := LandsIn.of_lift _ h₁
  have ht := LandsIn.of_lift _ h₂
  refine ⟨hs, ht, ?_⟩
  rw [← hs.eq_lift h₁, ← ht.eq_lift h₂]
  exact ⟨Sp.map_pre u, fun x => σ.apply_symm_apply _⟩

variable [ArtinKit] {k : Type} [Field k] {s t : k →+* ℂ}
  {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]

lemma Along.expresses_etTrans {Y : Cell (SchFT qbar)} {u : Sp qbar ⟶ Sp k}
    (f : Along Y X u) (p : ℕ) [Fact p.Prime] {σ : GQ}
    (h : u.pt (qbarPtAt σ) = Sp.pt s) (h' : u.pt qbarPt = Sp.pt t)
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) :
    Expresses (X.etTrans p σ b b').val
      (fun j => f.etLift p i h (b j))
      (fun j => f.etLift p i h' (b' j)) := by
  obtain ⟨hs,ht,rfl,he⟩ := lifts h h'
  have hb := X.expresses_etTrans p hs ht he b b'
  unfold geomEtLift at hb
  simp_rw [Along.pullET_etLift _ _ (geom_comp σ he) p i (map_qbarPtAt σ), geomAlong_comp] at hb
  rw [← f.bc_fac]
  simp_rw [etLift_lcomp]
  exact hb.map _

lemma expresses_etTrans_two {Y Y' : Cell (SchFT qbar)} {u u' : Sp qbar ⟶ Sp k}
    (f : Along Y X u) (f' : Along Y' X u')
    (p : ℕ) [Fact p.Prime] {σ : GQ}
    (h : u.pt qbarPt = Sp.pt s) (h' : u'.pt qbarPt = Sp.pt t)
    (g : Along Y' Y (Sp.map σ.toRingHom)) (e : Sp.map σ.toRingHom ≫ u = u')
    (he : g.comp' f _ e = f')
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) :
    Expresses (X.etTrans p σ b b').val
      (fun j => g.pullET p i (f.etLift p i h (b j)))
      (fun j => f'.etLift p i h' (b' j)) := by
  simp_rw [Along.pullET_etLift g f e p i (map_qbarPtAt σ), he]
  exact f'.expresses_etTrans ..

omit [ArtinKit] in
/-- Compatibility of places for two embeddings related by σ. -/
lemma qbarPtAt_lift (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ a, σ (hs.lift a) = ht.lift a) :
    (Sp.map ht.lift).pt (qbarPtAt σ) = Sp.pt s :=
  Along.pt_comp' (map_qbarPtAt σ) hs.pt_lift (geom_comp σ h)


/-! ## Naturality -/

variable {m : Type} [DecidableEq m] [Fintype m] (p : ℕ) [Fact p.Prime]

lemma etTrans_pull {l : Type} [Field l] {Y : Cell (SchFT l)} {u : Sp k ⟶ Sp l}
    (f : Along X Y u) {s' t' : l →+* ℂ}
    (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ a, σ (hs.lift a) = ht.lift a)
    (gs : u.pt (Sp.pt s) = Sp.pt s') (gt : u.pt (Sp.pt t) = Sp.pt t')
    (a : Basis m ℚ (Y.HB (Sp.pt s') ℚ i)) (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (a' : Basis m ℚ (Y.HB (Sp.pt t') ℚ i)) (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) :
    (LinearMap.toMatrix a' b' (f.pullB ℚ i gt)).map (algebraMap ℚ ℚ_[p]) *
      (Y.etTrans p σ a a').val =
    (X.etTrans p σ b b').val *
      (LinearMap.toMatrix a b (f.pullB ℚ i gs)).map (algebraMap ℚ ℚ_[p]) := by
  let g := X.bc (Sp.map ht.lift)
  have e := qbarPtAt_lift hs ht h
  have hf := (g.comp' f _ rfl).expresses_etTrans p
    (Along.pt_comp' e gs rfl) (Along.pt_comp' ht.pt_lift gt rfl) a a'
  simp_rw [Along.etLift_comp' g f rfl p i e gs,
    Along.etLift_comp' g f rfl p i ht.pt_lift gt] at hf
  symm
  exact hf.square (g.expresses_etTrans p e ht.pt_lift b b')
    ((Expresses.toMatrix a b _).mapₛₗ _)
    ((Expresses.toMatrix a' b' _).mapₛₗ _)
    (b'.formsBasis.map_bc (X.isBC_geomEtLift ..)).linearIndependent

lemma etTrans_shift {d j : ℤ} (z : d + j = i)
    (hs : LandsIn s qbar) (ht : LandsIn t qbar)
    {σ : GQ} (h : ∀ a, σ (hs.lift a) = ht.lift a)
    (a : Basis m ℚ ((X.shift d).HB (Sp.pt s) ℚ i))
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ j))
    (a' : Basis m ℚ ((X.shift d).HB (Sp.pt t) ℚ i))
    (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ j)) :
    (LinearMap.toMatrix a' b' (X.shiftB _ ℚ z).toLinearMap).map (algebraMap ℚ ℚ_[p]) *
      ((X.shift d).etTrans p σ a a').val =
    (X.etTrans p σ b b').val *
      (LinearMap.toMatrix a b (X.shiftB _ ℚ z).toLinearMap).map (algebraMap ℚ ℚ_[p]) := by
  let g := X.bc (Sp.map ht.lift)
  have e := qbarPtAt_lift hs ht h
  have hf := ((g.shift d).expresses_etTrans p e ht.pt_lift a a').map
    ((X.bch _).shiftETX (SFT.forget _) p z).toLinearMap
  simp only [LinearEquiv.coe_coe, Along.shiftETX_etLift] at hf
  symm
  exact hf.square (g.expresses_etTrans p e ht.pt_lift b b')
    ((Expresses.toMatrix a b _).mapₛₗ _)
    ((Expresses.toMatrix a' b' _).mapₛₗ _)
    (b'.formsBasis.map_bc (X.isBC_geomEtLift ..)).linearIndependent

end OAI.NumberTheory.Transcendence.Cell
