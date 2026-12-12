module

public import OAI.NumberTheory.Transcendence.Deep.Tray.PLQuotSh
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Modulo
public import OAI.NumberTheory.Transcendence.Geo.ModSh.QuotientRing

/-!
# Strict reduction modulo N

For a pre-log ring `P`, `P.modN n` is the quotient by `n`, endowed with
associated log structure. We give pointwise and sheaf versions;
see `ModNCoeffs` for the version on diagrams and interaction with charts.

Also `RingSh.red`, a version of `RingSh.mod` at a natural number
with stalks `Red`. This lets us align with period rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Deep (Red)

namespace PLRing

section
variable (P : PLRing) (n : ℕ)

def modNLog : Prelog (Red n P.A) :=
  (P.log.push (Red.of n P.A)).assoc

/-- Reduction modulo `n`, with associated log. -/
@[implicit_reducible]
def modN : PLRing where
  A := Red n P.A
  log := P.modNLog n

lemma modN_isLog : (P.modN n).log.IsLog :=
  Prelog.assoc_isLog _

instance modN_cancel [IsCancelMul P.M] : IsCancelMul (P.modN n).M := by
  have : IsCancelMul (P.log.push (Red.of n P.A)).M := ‹IsCancelMul P.M›
  exact inferInstanceAs (IsCancelMul (P.log.push (Red.of n P.A)).assoc.M)

def mkModN : P.Hom (P.modN n) :=
  (Prelog.Hom.comp (Prelog.toAssoc _) (P.log.pushHom (Red.of n P.A))).bundle

lemma mkModN_ring : (P.mkModN n).ring = Red.of n P.A := rfl

lemma mkModN_strict : (P.mkModN n).log.IsStrict :=
  (Prelog.toAssoc_strict _).comp (P.log.pushHom_strict _)

lemma isModN : (P.mkModN n).IsModN n :=
  Hom.isModN_mk (P.mkModN_strict n) (P.modN_isLog n)
    (Red.surj _ _) (fun _ => Red.zero)

lemma modN_kill : (n : (P.modN n).A) = 0 := (P.isModN n).kill
end

variable {P Q R : PLRing} {m n : ℕ}

lemma liftN_ring (hq : Q.log.IsLog) (g : P.Hom Q) (k : (n : Q.A) = 0) :
    ((P.isModN n).liftN hq g k).ring = Red.lift g.ring k :=
  RingHom.ext <| Red.ext fun x =>
    ((P.isModN n).lift_ring ..).trans (Red.lift_of g.ring k x).symm

namespace Hom
variable (u : P.Hom Q) (n : ℕ)

/-- Functoriality. -/
def modN : (P.modN n).Hom (Q.modN n) :=
  desc (P.mkModN_strict n) (Q.modN_isLog n) ((Q.mkModN n).comp u)
    (Red.map n u.ring) (RingHom.ext <| Red.map_of n u.ring)

lemma modN_ring : (u.modN n).ring = Red.map n u.ring := rfl

@[simp] lemma modN_mk : (u.modN n).comp (P.mkModN n) = (Q.mkModN n).comp u :=
  desc_comp ..

@[simp] lemma modN_mk_ring (x) :
    (u.modN n).ring ((P.mkModN n).ring x) = (Q.mkModN n).ring (u.ring x) :=
  congr_ring (u.modN_mk n) x

@[simp] lemma modN_mk_map (m) :
    (u.modN n).map ((P.mkModN n).map m) = (Q.mkModN n).map (u.map m) :=
  congr_map (u.modN_mk n) m

@[simp] lemma modN_mk_term (z) :
    (u.modN n).term ((P.mkModN n).term z) = (Q.mkModN n).term (u.term z) :=
  comp_eq (u.modN_mk n) z

@[simp] lemma modN_id : (id P).modN n = id _ := by
  apply (P.isModN n).ext (P.modN_isLog n)
  rw [modN_mk, comp_id, id_comp]

lemma modN_comp (v : Q.Hom R) (u : P.Hom Q) (n : ℕ) :
    (v.comp u).modN n = (v.modN n).comp (u.modN n) := by
  apply (P.isModN n).ext (R.modN_isLog n)
  rw [modN_mk, comp_assoc, modN_mk, ← comp_assoc, ← comp_assoc, modN_mk]

lemma modN_strict (h : u.log.IsStrict) : (u.modN n).log.IsStrict := by
  apply Prelog.Hom.IsStrict.of_comp _ (P.mkModN_strict n)
  change ((u.modN n).comp (P.mkModN n)).log.IsStrict
  rw [modN_mk]
  exact (Q.mkModN_strict n).comp h

lemma IsIso.modN {u : P.Hom Q} (h : u.IsIso) (n : ℕ) : (u.modN n).IsIso := by
  apply isIso (g := (u.symm h).modN n) <;>
    rw [← modN_comp] <;> simp

end Hom

section
open Hom (comp_assoc)

/-- Change modulus. -/
def lowerN (P : PLRing) (h : m ∣ n) : (P.modN n).Hom (P.modN m) :=
  Hom.desc (P.mkModN_strict n) (P.modN_isLog m) (P.mkModN m)
    (Red.lower h) (RingHom.ext <| Red.lower_of h)

variable (P) (h : m ∣ n)

lemma lowerN_ring : (P.lowerN h).ring = Red.lower h := rfl

@[simp] lemma lowerN_mk : (P.lowerN h).comp (P.mkModN n) = P.mkModN m :=
  Hom.desc_comp ..

@[simp] lemma lowerN_mk_ring (x) :
    (P.lowerN h).ring ((P.mkModN n).ring x) = (P.mkModN m).ring x :=
  Hom.congr_ring (P.lowerN_mk h) x

@[simp] lemma lowerN_mk_map (a) :
    (P.lowerN h).map ((P.mkModN n).map a) = (P.mkModN m).map a :=
  Hom.congr_map (P.lowerN_mk h) a

@[simp] lemma lowerN_mk_term (z) :
    (P.lowerN h).term ((P.mkModN n).term z) = (P.mkModN m).term z := by
  rw [← Hom.comp_term, lowerN_mk]

lemma lowerN_isModN : (P.lowerN h).IsModN m :=
  (P.isModN n).of_comp_modN (by rw [lowerN_mk]; exact P.isModN m)

@[simp] lemma lowerN_refl (h : n ∣ n) : P.lowerN h = .id _ := by
  apply (P.isModN n).ext (P.modN_isLog n)
  rw [lowerN_mk, Hom.id_comp]

lemma lowerN_comp {k : ℕ} (g : n ∣ k) :
    (P.lowerN h).comp (P.lowerN g) = P.lowerN (h.trans g) := by
  apply (P.isModN k).ext (P.modN_isLog m)
  rw [comp_assoc, lowerN_mk, lowerN_mk, lowerN_mk]

variable {P}

lemma lowerN_natural (u : P.Hom Q) :
    (Q.lowerN h).comp (u.modN n) = (u.modN m).comp (P.lowerN h) := by
  apply (P.isModN n).ext (Q.modN_isLog m)
  rw [comp_assoc, comp_assoc, Hom.modN_mk, lowerN_mk, Hom.modN_mk, ← comp_assoc, lowerN_mk]

end
end PLRing

namespace RingSh
variable {X : Site}

section
variable (R : RingSh X) {A : X.pt → Type*} [∀ p, CommRing (A p)] (e : ∀ p, A p ≃+* R p)

/-- Change to isomorphic stalks. -/
@[implicit_reducible]
def changeStalks : RingSh X where
  stalk := A
  sheets := {
    Good := fun s => R.Good (fun p x => e p (s p x))
    res i _ h := R.sheets.res i h
    locality h := R.sheets.locality h
    exists_good {p} a := by
      obtain ⟨U, x, s, hs, hx⟩ := R.sheets.exists_good (e p a)
      refine ⟨U, x, (fun q y => (e q).symm (s q y)),
        hs.congr (fun q _ => ((e q).apply_symm_apply _).symm), ?_⟩
      simp only [hx, RingEquiv.symm_apply_apply]
    local_eq h k p x t := by
      obtain ⟨V, y, i, h', k'⟩ := R.sheets.local_eq h k x (congrArg (e p) t)
      exact ⟨V, y, i, h', fun q z => (e q).injective (k' q z)⟩
  }
  good_zero := R.good_zero.congr fun p _ => (map_zero (e p)).symm
  good_one := R.good_one.congr fun p _ => (map_one (e p)).symm
  good_add h k := (R.good_add h k).congr fun p _ => (map_add (e p) _ _).symm
  good_neg h := (R.good_neg h).congr fun p _ => (map_neg (e p) _).symm
  good_mul h k := (R.good_mul h k).congr fun p _ => (map_mul (e p) _ _).symm

def changeStalksEquiv : (R.changeStalks e).Equiv R :=
  ⟨e, fun _ _ h => h⟩

lemma changeStalksEquiv_stalk (p) : R.changeStalksEquiv e p = e p := rfl
end

variable (R : RingSh X) (n : ℕ)

/-- Version of `R.mod n` with stalks `Red`. -/
@[implicit_reducible]
def red : RingSh X :=
  (R.mod n).changeStalks (A := fun p => Red n (R p)) (fun _ => Red.mathlib)

def redEquiv : (R.red n).Equiv (R.mod n) :=
  changeStalksEquiv ..

lemma redEquiv_stalk (p) : R.redEquiv n p = Red.mathlib := rfl

def redToMod : (R.red n).Hom (R.mod n) :=
  (R.redEquiv n).toHom

def modToRed : (R.mod n).Hom (R.red n) :=
  (R.redEquiv n).symm.toHom

lemma redToMod_stalk (p) : R.redToMod n p = Red.mathlib.toRingHom := rfl

lemma modToRed_stalk (p) : R.modToRed n p = Red.mathlib.symm.toRingHom := rfl

lemma modToRed_redToMod (p x) : R.modToRed n p (R.redToMod n p x) = x :=
  (R.redEquiv n p).symm_apply_apply x

lemma redToMod_modToRed (p x) : R.redToMod n p (R.modToRed n p x) = x :=
  (R.redEquiv n p).apply_symm_apply x

def mkRed : R.Hom (R.red n) where
  stalk p := Red.of n (R p)
  good _ _ hx :=
    ((R.mkMod n).good hx).congr fun _ _ => (Red.mathlib_of _).symm

lemma mkRed_stalk (p) : R.mkRed n p = Red.of n (R p) := rfl

lemma redToMod_mkRed (p x) :
    R.redToMod n p (R.mkRed n p x) = R.mkMod n p x :=
  Red.mathlib_of _

lemma modToRed_mkMod (p x) :
    R.modToRed n p (R.mkMod n p x) = R.mkRed n p x := by
  rw [← redToMod_mkRed, modToRed_redToMod]

variable {R} {Y : Site} {S : RingSh Y} {d : Geom Y X}

lemma modToRed_natural (u : Map d R S) (p x) :
    S.modToRed n p (u.mapModNat n p x) = Red.map n (u p) (R.modToRed n (d p) x) := by
  obtain ⟨x, rfl⟩ := R.mkMod_surjective n (d p) x
  rw [Map.mapModNat_mk, modToRed_mkMod, modToRed_mkMod]
  exact (Red.map_of ..).symm

lemma redToMod_natural (u : Map d R S) (p x) :
    S.redToMod n p (Red.map n (u p) x) = u.mapModNat n p (R.redToMod n (d p) x) := by
  apply (S.redEquiv n p).symm.injective
  change S.modToRed n p _ = S.modToRed n p _
  rw [modToRed_redToMod, modToRed_natural, modToRed_redToMod]

end RingSh

attribute [local implicit_reducible] Geom.id Geom.comp

namespace PLRingSh

variable {X : Site} {Y : Site} {Z : Site}

section
variable (P : PLRingSh X) (n : ℕ)

-- Named definition to keep unification from unfolding the construction.
def modNSheets : Sheets (fun p => ((P.stalk p).modN n).M) :=
  (P.log.pull (.ofId (P.A.mkRed n))).sheets

@[implicit_reducible]
def modNLog : PrelogSh (P.A.red n) where
  stalk p := (P.stalk p).modNLog n
  sheets := P.modNSheets n
  hasMul := by exact (P.log.pull (.ofId (P.A.mkRed n))).hasMul
  good := by exact (P.log.pull (.ofId (P.A.mkRed n))).good

/-- Strict reduction mod `n`. -/
@[implicit_reducible]
def modN : PLRingSh X where
  A := P.A.red n
  log := P.modNLog n

lemma modN_A : (P.modN n).A = P.A.red n := rfl

lemma modN_stalk (p) : (P.modN n).stalk p = (P.stalk p).modN n := rfl

lemma modN_isLog : (P.modN n).log.IsLog :=
  fun p => (P.stalk p).modN_isLog n

lemma modN_cancel (p) (h : IsCancelMul (P.M p)) :
    IsCancelMul ((P.modN n).M p) :=
  @PLRing.modN_cancel (P.stalk p) n h

lemma modN_kill (p) : (n : (P.modN n).A p) = 0 :=
  (P.stalk p).modN_kill n

def mkModN : P.Hom (P.modN n) where
  ring := .ofId (P.A.mkRed n)
  log := {
    stalk p := ((P.stalk p).mkModN n).log
    good := by exact (P.log.pullMap (.ofId (P.A.mkRed n))).good
  }

lemma mkModN_ring : (P.mkModN n).ring = .ofId (P.A.mkRed n) := rfl

lemma mkModN_stalk (p) : (P.mkModN n).stalk p = (P.stalk p).mkModN n := rfl

lemma isModN : (P.mkModN n).IsModN n :=
  fun p => (P.stalk p).isModN n
end

variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {d : Geom Y X} {e : Geom Z Y}

namespace Map

def modN (u : P.Map Q d) (n : ℕ) : (P.modN n).Map (Q.modN n) d :=
  (P.isModN n).ofStalk (Q.modN_isLog n) (u.post (Q.mkModN n))
    (fun p => (u.stalk p).modN n)
    (fun p => (u.stalk p).modN_mk n)

lemma modN_stalk (u : P.Map Q d) (n : ℕ) (p) :
    (u.modN n).stalk p = (u.stalk p).modN n := rfl

lemma modN_stalk' (u : P.Map Q d) (n : ℕ) (p q h) :
    (u.modN n).stalk' p q h = (u.stalk' p q h).modN n := by
  subst q; rfl

lemma modN_ring (u : P.Map Q d) (n : ℕ) (p) :
    (u.modN n).ring p = Red.map n (u.ring p) := rfl

@[simp] lemma modN_pre_mk (u : P.Map Q d) (n : ℕ) :
    (u.modN n).pre (P.mkModN n) = u.post (Q.mkModN n) :=
  IsQuot.ofStalk_pre ..

lemma modN_strict {u : P.Map Q d} (n : ℕ) (h : u.log.IsStrict) :
    (u.modN n).log.IsStrict :=
  fun p => (u.stalk p).modN_strict n (h p)

@[simp] lemma modN_id (n : ℕ) : (id P).modN n = id _ :=
  ext_stalk (fun p => PLRing.Hom.modN_id (P := P.stalk p) n)

lemma modN_comp (v : Q.Map R e) (u : P.Map Q d) (n : ℕ) :
    (v.comp u).modN n = (v.modN n).comp (u.modN n) :=
  ext_stalk (fun p => PLRing.Hom.modN_comp (v.stalk p) (u.stalk (e p)) n)

lemma modN_pre {P' : PLRingSh X} (u : P.Map Q d) (v : P'.Hom P) (n : ℕ) :
    (u.pre v).modN n = (u.modN n).pre (v.modN n) :=
  ext_stalk (fun p => PLRing.Hom.modN_comp (u.stalk p) (v.stalk (d p)) n)

lemma modN_post {Q' : PLRingSh Y} (u : P.Map Q d) (v : Q.Hom Q') (n : ℕ) :
    (u.post v).modN n = (u.modN n).post (v.modN n) :=
  ext_stalk (fun p => PLRing.Hom.modN_comp (v.stalk p) (u.stalk p) n)

end Map

namespace Arrow

@[implicit_reducible]
def modN (u : P.Arrow Q) (n : ℕ) : (P.modN n).Arrow (Q.modN n) :=
  (u.toMap.modN n).arrow

lemma modN_base (u : P.Arrow Q) (n : ℕ) : (u.modN n).base = u.base := rfl

lemma modN_stalk (u : P.Arrow Q) (n : ℕ) (p) :
    (u.modN n).stalk p = (u.stalk p).modN n := rfl

@[simp] lemma modN_id (n : ℕ) : (id P).modN n = id _ :=
  congrArg Map.arrow (Map.modN_id n)

lemma modN_comp (v : Q.Arrow R) (u : P.Arrow Q) (n : ℕ) :
    (v.comp u).modN n = (v.modN n).comp (u.modN n) :=
  congrArg Map.arrow (Map.modN_comp v.toMap u.toMap n)

@[simp] lemma modN_mk (u : P.Arrow Q) (n : ℕ) :
    (u.modN n).comp (P.mkModN n).arrow = (Q.mkModN n).arrow.comp u := by
  rw [modN, ← Map.pre_arrow, Map.modN_pre_mk, Map.post_arrow, toMap_arrow]

end Arrow

@[simp] lemma Map.modN_arrow (u : P.Map Q d) (n : ℕ) :
    (u.modN n).arrow = u.arrow.modN n := rfl

section
variable (P) {m n : ℕ} (h : m ∣ n)

/-- Change modulus. -/
def lowerN : (P.modN n).Hom (P.modN m) :=
  (P.isModN n).ofStalk (P.modN_isLog m) (P.mkModN m)
    (fun p => (P.stalk p).lowerN h)
    (fun p => (P.stalk p).lowerN_mk h)

lemma lowerN_stalk (p) : (P.lowerN h).stalk p = (P.stalk p).lowerN h := rfl

lemma lowerN_ring (p) : (P.lowerN h).ring p = Red.lower h := rfl

lemma lowerN_isModN : (P.lowerN h).IsModN m :=
  fun p => (P.stalk p).lowerN_isModN h

@[simp] lemma lowerN_pre_mk : (P.lowerN h).pre (P.mkModN n) = P.mkModN m :=
  Map.IsQuot.ofStalk_pre ..

@[simp] lemma lowerN_mk :
    (P.lowerN h).arrow.comp (P.mkModN n).arrow = (P.mkModN m).arrow :=
  Map.IsQuot.ofStalk_comp ..

@[simp] lemma lowerN_refl (h : n ∣ n) : P.lowerN h = .id _ :=
  Map.ext_stalk (fun p => (P.stalk p).lowerN_refl h)

lemma lowerN_pre {k : ℕ} (g : n ∣ k) :
    (P.lowerN h).pre (P.lowerN g) = P.lowerN (h.trans g) :=
  Map.ext_stalk (fun p => (P.stalk p).lowerN_comp h g)

lemma lowerN_comp {k : ℕ} (g : n ∣ k) :
    (P.lowerN h).arrow.comp (P.lowerN g).arrow = (P.lowerN (h.trans g)).arrow := by
  rw [← Map.pre_arrow, lowerN_pre]

variable {P}

lemma lowerN_post_modN (u : P.Map Q d) :
    (u.modN n).post (Q.lowerN h) = (u.modN m).pre (P.lowerN h) :=
  Map.ext_stalk (fun p => PLRing.lowerN_natural h (u.stalk p))

lemma lowerN_natural (u : P.Arrow Q) :
    (Q.lowerN h).arrow.comp (u.modN n) = (u.modN m).comp (P.lowerN h).arrow := by
  rw [Arrow.modN, Arrow.modN, ← Map.post_arrow, lowerN_post_modN, Map.pre_arrow]

end

end PLRingSh

end OAI.NumberTheory.Transcendence
