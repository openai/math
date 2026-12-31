module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Adapted
public import Mathlib.RingTheory.RingHom.Etale

/-!
# Hasse flags API
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG _root_.OAI.NumberTheory.Langlands.Witt Pair

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}

structure FlagAt (p : ℕ) [Fact p.Prime] (n b D : ℕ) (A : Type)
    [CommRing A] [ZeroCast A p] [PerfectRing A p] : Prop where
  unique {x : Pair p D n A} {s : Sig b n} (h : x.Margin b)
    (hs : x.HasSig s) : Subsingleton (x.Graph s)
  stable [Nontrivial A] {x : Pair p D n A} {s : Sig b n} (h : x.Margin b)
    (hs : x.HasSig s) : s.Stable
  map {x : Pair p D n A} {s : Sig b n} (h : x.Margin b)
    (hs : x.HasSig s) {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p]
    (φ : A →+* B) : (x.map φ).HasSig s
  field {x : Pair p D n A} {s : Sig b n} (h : x.Margin b)
    (hs : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      (x.map φ).HasSig s) : x.HasSig s
  arrow {x y : Pair p D n A} {s : Sig b n} {g} (h : x.Margin b)
    (a : x.Arrow y g) : x.HasSig s ↔ y.HasSig s
  order [Nontrivial A] {x : Pair p D n A} {s t : Sig b n} (h : x.Margin b)
    (hs : x.HasSig s) (g : x.Graph t) : s ≤ t
  closed {x : Pair p D n A} (h : x.Margin b)
    (S : Set (Sig b n)) (hS : IsLowerSet S) :
    ∃ I : Ideal A, ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      (∃ s ∈ S, (x.map φ).HasSig s) ↔ I ≤ RingHom.ker φ
  adapted_mul {s : Sig b n} {T : MatUnit n (Ghost p A)} (h : (std D T).Margin b)
    (hs : (std D T).HasSig s) {f} (hf : Adapted D s T f) (g) :
    Adapted D s T (f * g) ↔ s.Roof p D g
  adapted_arrow {s : Sig b n} {T U : MatUnit n (Ghost p A)}
    (h : (std D T).Margin b)
    (g : MatUnit n (WittVector p A))
    (a : (std D T).Arrow (std D U) (MatUnit.map (algebraMap _ _) g))
    (f) :
    Adapted D s T f ↔
      Adapted D s U (MatUnit.map WittVector.constantCoeff g * f)
  adapted_exists {s : Sig b n} {T : MatUnit n (Ghost p A)} (h : (std D T).Margin b)
    (hs : (std D T).HasSig s) (hd : 0 < D) :
    ∃ (B : Type) (_ : CommRing B) (_ : ZeroCast B p) (_ : PerfectRing B p)
      (φ : A →+* B), φ.Etale ∧ Function.Surjective (PrimeSpectrum.comap φ) ∧
        ∃ f, Adapted D s (MatUnit.map (Ghost.map φ) T) f
  adapted_pass {s : Sig b n} {T : MatUnit n (Ghost p A)} (h : (std D T).Margin b)
    (hs : (std D T).HasSig s) (f) : Adapted D s T f ↔ Pass D s T f

class FlagAPI : Prop where
  flag (p : ℕ) [Fact p.Prime] (n b D : ℕ) (A : Type)
    [CommRing A] [ZeroCast A p] [PerfectRing A p] :
    FlagAt p n b D A
  exists_sig {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    {x : Pair p D n K} (h : x.Margin b) : ∃ s : Sig b n, x.HasSig s

variable {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]

lemma flags [FlagAPI] : FlagAt p n b D A := FlagAPI.flag ..

namespace Pair

variable {s t : Sig b n}

omit [ZeroCast A p] [PerfectRing A p] in
lemma Adapted.map {T : MatUnit n (Ghost p A)} {f} (h : Adapted D s T f)
    {B : Type} [CommRing B] [ZeroCast B p] [PerfectRing B p] (φ : A →+* B) :
    Adapted D s (MatUnit.map (Ghost.map φ) T) (MatUnit.map φ f) := by
  intro K _ _ _ ψ
  have a := h (ψ.comp φ)
  rw [Ghost.map_comp] at a
  exact a

variable [FlagAPI] {x : Pair p D n A}

lemma HasSig.unique [Nontrivial A] (hs : x.HasSig s) (h : x.Margin b)
    (ht : x.HasSig t) : s = t :=
  le_antisymm (flags.order h hs ht.choose) (flags.order h ht hs.choose)

lemma HasSig.full (hs : x.HasSig s) (h : x.Margin b) (g : x.Graph s) : g.Full :=
  have := flags.unique h hs
  (Subsingleton.elim hs.choose g) ▸ hs.choose_spec

noncomputable def Margin.sig {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    {x : Pair p D n K} (h : x.Margin b) : Sig b n :=
  (FlagAPI.exists_sig h).choose

lemma Margin.hasSig {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]
    {x : Pair p D n K} (h : x.Margin b) : x.HasSig h.sig :=
  (FlagAPI.exists_sig h).choose_spec

end Pair
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
