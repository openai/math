module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Plus
public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.FromEt
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Hcell

/-!
# Étale side of integral period evaluation

`PM.ét`: comparison from étale cohomology with constant period
coefficients, into cohomology with plus period coefficients on the
valuation sites. `étRaw` is the same without plus.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.PM

attribute [local irreducible] tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ)
variable {I J : Type*} [Category* I] [Category* J]
variable {G H : J ⥤ PairScheme} [Admissible p G] [Admissible p H]
variable {R A : Type} [CommRing R] [CommRing A] [FontaineBase p R] [FontaineBase p A]
variable (u : ValBase G R) (W : Cell J) (i : ℤ)

abbrev left (G : J ⥤ PairScheme) := G ⋙ Arrow.leftFunc

abbrev leftMap (η : G ⟶ H) : left G ⟶ left H :=
  Functor.whiskerRight η Arrow.leftFunc

/-- Valuation sites are over étale sites of the left schemes. -/
abbrev toEt (G : J ⥤ PairScheme) :
    (valSites.pre G).Map (etSites.pre (left G)) :=
  valLeft.pre G

omit [Admissible p G] [Admissible p H] in
lemma toEt_natural (η : G ⟶ H) :
    (toEt H).comp (valSites.preMap η) = (etSites.preMap (leftMap η)).comp (toEt G) :=
  Sites.Map.ext (funext fun i => (valLeft.naturality (η.app i)).symm)

/-- The comparison. -/
def ét :
    W.HEX (left G) (PD p R s.len n) i →+ (vPlus p s n G).hcell W i :=
  (scalPlus p s n u).fromEt (toEt G) W i

/-- The comparison without plus resolution. -/
def étRaw :
    W.HEX (left G) (PD p R s.len n) i →+ (vCoeffs p s n G).hcell W i :=
  (scal p s n u).fromEt (toEt G) W i

variable {W i}

lemma ét_hcell (x : W.HEX (left G) (PD p R s.len n) i) :
    ét p s n u W i x =
      (scalPlus p s n u).hcell W i ((toEt G).restrict W _ i (W.hcellEX (left G) _ i x)) :=
  (scalPlus p s n u).fromEt_hcell (toEt G) W i x

lemma ét_eq_raw (x : W.HEX (left G) (PD p R s.len n) i) :
    ét p s n u W i x = (basePlus p s n G).hcell W i (étRaw p s n u W i x) :=
  ((scal p s n u).fromEt_post (toEt G) (basePlus p s n G).cdga x).symm

lemma ét_smul (r : PD p R s.len n) (x : W.HEX (left G) (PD p R s.len n) i) :
    ét p s n u W i (r • x) = (scalPlus p s n u).act r (ét p s n u W i x) :=
  (scalPlus p s n u).fromEt_smul (toEt G) W i r x

lemma hpull_ét {W' : Cell J} (f : W' ⟶ W) (x : W.HEX (left G) (PD p R s.len n) i) :
    (vPlus p s n G).hpull f i (ét p s n u W i x) =
      ét p s n u W' i (Cell.pullEX (left G) _ i f x) :=
  (scalPlus p s n u).hpull_fromEt (toEt G) i f x

lemma hpre_ét (F : I ⥤ J) (X : Cell I) (x : (X.map F).HEX (left G) (PD p R s.len n) i) :
    (vPlus p s n G).hpre F X i (ét p s n u _ i x) =
      ét p s n (u.reindex F) X i (X.mapEX F (left G) _ i x) :=
  (scalPlus p s n u).hpre_fromEt (toEt G) i F X x

lemma shift_ét {d j : ℤ} (h : d + j = i)
    (x : (W.shift d).HEX (left G) (PD p R s.len n) i) :
    W.HShift (vPlus p s n G).cdga.cx.Rsections h (ét p s n u _ i x) =
      ét p s n u W j (W.shiftEX (left G) _ h x) :=
  (scalPlus p s n u).shift_fromEt (toEt G) h x

lemma pull_ét (η : G ⟶ H) (v : ValBase H A) (σ : A →+* R) (w : v.pull η = u.pre σ)
    (x : W.HEX (left H) (PD p A s.len n) i) :
    (pullPlus p s n η).hcell W i (ét p s n v W i x) =
      ét p s n u W i (W.postEX (left G) i (PD.map p s.len n σ).toAddMonoidHom
        (W.natEX _ i (leftMap η) x)) :=
  (pull_scalPlus p s n u η v σ w).fromEt _ (toEt_natural η) x

lemma ét_pre (σ : A →+* R) (x : W.HEX (left G) (PD p A s.len n) i) :
    ét p s n (u.pre σ) W i x =
      ét p s n u W i (W.postEX (left G) i (PD.map p s.len n σ).toAddMonoidHom x) := by
  unfold ét
  rw [scalPlus_pre, CDGACoeffs.ConstMap.fromEt_pre]

lemma pull_ét' (η : H ⟶ G) (x : W.HEX (left G) (PD p R s.len n) i) :
    (pullPlus p s n η).hcell W i (ét p s n u W i x) =
      ét p s n (u.pull η) W i (W.natEX _ i (leftMap η) x) := by
  rw [pull_ét _ _ _ (u.pull η) η u (.id _) (by simp)]
  rw [show (PD.map p s.len n (.id R)).toAddMonoidHom = AddMonoidHom.id _ from
      AddMonoidHom.ext fun _ => PD.map_id ..,
    Cell.postEX_id]
  rfl

variable {s n} in
lemma lower_ét {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n)
    (x : W.HEX (left G) (PD p R s.len n) i) :
    (lowerPlus p G k h).hcell W i (ét p s n u W i x) =
      ét p t m u W i (W.postEX (left G) i
        (PD.lower (Cut.len_mono k) (ENat.natCast_le_natCast.mpr h)).toAddMonoidHom x) :=
  (lower_scalPlus p u k h).fromEt_hom (toEt G) x

lemma φ_ét (x : W.HEX (left G) (PD p R ⊤ n) i) :
    (φPlus p n G).hcell W i (ét p .coarse n u W i x) =
      ét p .coarse n u W i (W.postEX (left G) i PD.φ.toAddMonoidHom x) :=
  (φ_scalPlus p n u).fromEt_hom (toEt G) x

end OAI.NumberTheory.Transcendence.Deep.PM
