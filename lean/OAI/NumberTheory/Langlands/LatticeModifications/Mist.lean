module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Precision transport for individual turns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Gauge Tags.String

section
variable {n : ℕ} {E : Type} {P : Profile n E} {θ : Equiv.Perm E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {F : A ≃+* A} {G : R ≃+* R} {D : Tags P A R}

lemma Tags.Uses.twist_close (h : D.Uses θ F G)
    (I : Ideal R) (x y : Coset n E A R) :
    Coset.Close I (D.twist x) (D.twist y) ↔
      Coset.Close (I.comap G.toRingHom) x y := by
  obtain ⟨x,rfl⟩ := Coset.mk_surjective x
  obtain ⟨y,rfl⟩ := Coset.mk_surjective y
  have hg : Function.Surjective (wind (n:=n) θ F 1) :=
    fun x => ⟨wind θ F (-1) x, by rw [← wind_add,add_neg_cancel,wind_zero]⟩
  rw [twist_mk,twist_mk,Coset.close_mk,Coset.close_mk,hg.exists,← h.wind_one]
  exact exists_congr fun i => by rw [h.map_wind,← map_mul,Gauge.wind_one,congr_shiftMap]

end

namespace FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q r : l.Quake} {s t : Bool}
  {x z : q.String s} {y w : r.String t} {i : S.Leg} {d : ℝ}

local notation "I" => Tags.depth p (Tilt p (Cp p))

lemma twist_close (q : l.Quake) (s d) (x y) :
    Coset.Close (I (p*d)) ((q.tags s).twist x) ((q.tags s).twist y) ↔
      Coset.Close (I d) x y := by
  have h : (I (p*d)).comap Witt.Frame.frob.toRingHom = I d := by
    ext a
    exact Tags.frob_mem_depth
  rw [(uses q s).twist_close,h]

lemma Ident.synch (h : Ident x y) (g : Ident z w) (e : Synch d x z) :
    Synch d y w where
  lat j := by
    let i : (q.profile s).Vertex := Fin.cast (congrArg Nat.succ (word_length_eq ..)) j
    rw [← h.lat i j rfl,← g.lat i j rfl];exact e.lat _
  aux j := by rw [← h.aux j, ← g.aux j]; exact e.aux _

lemma Same.synch (h : Same q s r t) (e : Synch d x z) :
    Synch d (h.equiv x) (h.equiv z) :=
  (h.ident_equiv _).synch (h.ident_equiv _) e

lemma close_io (i : S.Leg)
    (a : ∀ j, Coset.Close (I d) (inlet x j) (inlet z j) ∧
      Coset.Close (I d) (outlet x j) (outlet z j)) :
    ∀ j, Coset.Close (I d) (x.lat j) (z.lat j) := by
  have b (j : (q.profile s).Leg) :
      Coset.Close (I d) (x.lat j.castSucc) (z.lat j.castSucc) ∧
        Coset.Close (I d) (x.lat j.succ) (z.lat j.succ) := by
    obtain ⟨j,rfl⟩ := (q.arr s).legEquiv.symm.surjective j
    exact a j
  intro j
  cases j using Fin.cases with
  | zero => exact (b ⟨0,((q.arr s).legEquiv.symm i).pos⟩).1
  | succ j => exact (b j).2

private lemma extens (p : Nat.Primes) (hd : 0 ≤ d) : d ≤ p*d :=
  le_mul_of_one_le_left hd (by exact_mod_cast p.prop.one_lt.le)

lemma Rolls.synch (h : Rolls i x y) (g : Rolls i z w) (hd : 0 ≤ d) (e : Synch d x z) :
    Synch d y w where
  lat := close_io i fun j => by
    by_cases hj : j=i
    · rw [hj,h.prev_i,g.prev_i,h.post_i,g.post_i]
      exact ⟨((twist_close ..).mpr (e.lat _)).mono (Tags.depth_antitone (extens p hd)),
        ((twist_close ..).mpr (e.lat _)).mono (Tags.depth_antitone (extens p hd))⟩
    · rw [h.prev_leg j hj,g.prev_leg j hj,h.post_leg j hj,g.post_leg j hj]
      exact ⟨e.lat _,e.lat _⟩
  aux j := by rw [h.aux,g.aux]; exact e.aux _

lemma Rolls.synch_back (h : Rolls i x y) (g : Rolls i z w)
    (hd : 0 ≤ d) (e : Synch (p*d) y w) :
    Synch d x z := by
  have e' := e.mono (extens p hd)
  constructor
  · refine close_io i fun j => ?_
    by_cases hj : j=i
    · rw [hj, ← twist_close q s,← h.prev_i,← g.prev_i]
      refine ⟨e.lat _, (twist_close q s ..).mp ?_⟩
      rw [← h.post_i,← g.post_i]
      exact e.lat _
    · rw [← h.prev_leg j hj,← g.prev_leg j hj,← h.post_leg j hj,← g.post_leg j hj]
      exact ⟨e'.lat _,e'.lat _⟩
  · intro j; erw [← h.aux,← g.aux];exact e'.aux _

lemma Rotate.synch (h : Rotate i q s r t) (hd : 0 ≤ d) (e : Synch d x z) :
    Synch d (h.equiv x) (h.equiv z) :=
  (h.rolls_equiv x).synch (h.rolls_equiv z) hd e

lemma Rotate.synch_symm (h : Rotate i q s r t) (hd : 0 ≤ d) (e : Synch (p*d) y w) :
    Synch d (h.equiv.symm y) (h.equiv.symm w) :=
  (h.rolls_equiv _).synch_back (h.rolls_equiv _) hd (by simpa)
