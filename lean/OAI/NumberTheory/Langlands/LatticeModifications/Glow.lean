module

public import OAI.NumberTheory.Langlands.AF.Pairs
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Pairing through lens and spectator extensions

Descent under crossed spectators via sails. Applied to the two candidate
arrows on an auxiliary wire coming from a Day.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {H' : I → Heart}

namespace Heart.Clasp
variable {C : Ac.{0}} {E : AF C (step U H').C}
  {X Y Z : C} {X' Y' Z' : ∀ i, (H' i).C}
  (x : Clasp E X X') (y : Clasp E Y Y') (z : Clasp E Z Z')

/-- Transport to old coefficients. -/
def dawn (f : ∀ i, Mor (X' i) (Y' i)) : Mor (E X) (E Y) :=
  x.iso.hom ≫ₐ x.map y f ≫ₐ y.iso.inv

theorem dawn_seq (f g) :
    x.dawn y f ≫ₐ y.dawn z g = x.dawn z (fun i => f i ≫ₐ g i) := by
  simp only [dawn, map_seq x y z f g, Mor.seq_assoc, raₐ% IsoA.inv_hom]

theorem dawn_zero : x.dawn y (fun _ => 0) = 0 := by simp [dawn]

theorem dawn_add (f g) :
    x.dawn y (fun i => f i + g i) = x.dawn y f + x.dawn y g := by
  simp [dawn, Mor.add_seq, Mor.seq_add]

variable {x y z}

theorem Rel.dawn {a f} (h : x.Rel y a f) : x.dawn y f = E.map a := by
  unfold Rel at h
  simp [Clasp.dawn, h, lift, Mor.seq_assoc, raₐ% IsoA.hom_inv]

theorem Sail.dawn {a p f} (h : x.Sail y a p f) :
    x.dawn y f = x.dawn x p ≫ₐ E.map a := by
  simp [Clasp.dawn, ← h.eq, lift, Mor.seq_assoc]

theorem Sail.epic {a p f} (h : x.Sail y a p f) : (x.dawn x p).Epic :=
  x.iso.hom_epic.seq (h.isIso.epic.seq x.iso.inv_epic)

/-- A square in both numerator and denominator gives a square through
the fraction. -/
theorem Sail.dawn_sq {a p f} (h : x.Sail y a p f)
    {V : C} {V' : ∀ i, (H' i).C} {v : Clasp E V V'}
    {b q g} (k : z.Sail v b q g)
    (u : ∀ i, Mor (X' i) (Z' i)) (t : ∀ i, Mor (Y' i) (V' i))
    (den : ∀ i, p i ≫ₐ u i = u i ≫ₐ q i)
    (num : ∀ i, f i ≫ₐ t i = u i ≫ₐ g i) :
    E.map a ≫ₐ y.dawn v t = x.dawn z u ≫ₐ E.map b := by
  apply h.epic.cancel.mp
  rw [← Mor.seq_assoc, ← h.dawn, ← Mor.seq_assoc _ (x.dawn z u),
      dawn_seq x y, funext num, ← dawn_seq x z, k.dawn, ← Mor.seq_assoc, dawn_seq x z,
      dawn_seq x x, funext den]

end Heart.Clasp

namespace Lens
variable {B : Bench} {H : Heart} {B' : I → Bench}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y Z : B.N} {X' Y' Z' : ∀ i, (B' i).N}
  (L : Lens e U e')
  (P : AF.Pairs L.E L.E)
  (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z')

def dawn (f : ∀ i, (B' i).Arr (X' i) (Y' i)) :=
  (L.clasp x).dawn (L.clasp y) fun i => (e' i).map (f i)

def Duo (f g : ∀ i, (B' i).Arr (X' i) (Y' i)) : Prop :=
  P.rel (L.dawn x y f) (L.dawn x y g)

/-- Paired even after any matched spectator. -/
def Gleam (f g : ∀ i, (B' i).Arr (X' i) (Y' i)) : Prop :=
  ∀ ⦃R R'⦄ (z : L.Cross R R'), L.Duo P (L.tensor z x) (L.tensor z y)
    (fun i => (B' i).A.wl _ (f i)) (fun i => (B' i).A.wl _ (g i))

theorem dawn_seq (f g) :
    L.dawn x y f ≫ₐ L.dawn y z g = L.dawn x z (fun i => f i ≫ₐ g i) := by
  rw [dawn,dawn,Heart.Clasp.dawn_seq,dawn]
  simp_rw [Bench.Eye.map_seq]

variable {L P x y z} {f g : ∀ i, (B' i).Arr (X' i) (Y' i)}

theorem Rel.duo (P : AF.Pairs L.E L.E) {a} (h : L.Rel x y a f) : L.Duo P x y f f := by
  unfold Duo dawn
  rw [h.clasp.dawn]
  exact P.map _

theorem Rel.gleam (P : AF.Pairs L.E L.E) {a} (h : L.Rel x y a f) :
    L.Gleam P x y f f := fun _ _ z => (h.wl z).duo P

theorem Duo.seq {f' g'} (h : L.Duo P x y f g) (k : L.Duo P y z f' g') :
    L.Duo P x z (fun i => f i ≫ₐ f' i) (fun i => g i ≫ₐ g' i) := by
  unfold Duo
  rw [← dawn_seq L x y z, ← dawn_seq L x y z]
  exact P.seq h k

theorem Gleam.seq {f' g'} (h : L.Gleam P x y f g) (k : L.Gleam P y z f' g') :
    L.Gleam P x z (fun i => f i ≫ₐ f' i) (fun i => g i ≫ₐ g' i) := by
  intro _ _ w
  simpa only [Active.wl_seq] using (h w).seq (k w)

theorem Gleam.duo (h : L.Gleam P x y f g) : L.Duo P x y f g := by
  simpa only [Active.wl_unit, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom,
      AF.map_aid, Mor.aid_seq] using
    ((L.lunit_inv x).rel.duo P).seq ((h L.unit).seq ((L.lunit y).rel.duo P))

variable (z) in
theorem Gleam.wl (h : L.Gleam P x y f g) :
    L.Gleam P (L.tensor z x) (L.tensor z y)
      (fun i => (B' i).A.wl _ (f i))
      (fun i => (B' i).A.wl _ (g i)) := by
  intro _ _ r
  simpa only [Active.wl_assoc, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom,
      AF.map_aid, Mor.aid_seq] using
    ((L.assoc_inv r z x).rel.duo P).seq ((h (L.tensor r z)).seq ((L.assoc r z y).rel.duo P))

variable (z) in
theorem Gleam.wr (h : L.Gleam P x y f g) :
    L.Gleam P (L.tensor x z) (L.tensor y z)
      (fun i => (B' i).A.wr (f i) _) (fun i => (B' i).A.wr (g i) _) := by
  have := ((L.braid_inv z x).rel.gleam P).seq ((h.wl z).seq ((L.braid z y).rel.gleam P))
  simpa only [Active.wl_braid, ← Mor.seq_assoc, ← AF.map_seq, IsoA.inv_hom,
    AF.map_aid, Mor.aid_seq] using @this


variable {V : B.N} {V' : ∀ i, (B' i).N} {v : L.Cross V V'}

/-- Change of crossed spectator, along an isomorphism realized by a fraction
whose terms each commute with the candidate. -/
theorem Sail.dawn_wl {a p q} (s : L.Sail z v a p q)
    (hp : ∀ i, (B' i).A.Commute (p i) (f i))
    (hq : ∀ i, (B' i).A.Commute (q i) (f i))
    (x : L.Cross X X') (y : L.Cross Y Y') :
    L.E.map (e.map (B.A.wr a X)) ≫ₐ
      L.dawn (L.tensor v x) (L.tensor v y) (fun i => (B' i).A.wl _ (f i)) =
    L.dawn (L.tensor z x) (L.tensor z y) (fun i => (B' i).A.wl _ (f i)) ≫ₐ
      L.E.map (e.map (B.A.wr a Y)) := by
  apply (s.wr x).clasp.dawn_sq (s.wr y).clasp
  · intro i
    rw [← Bench.Eye.map_seq, ← Bench.Eye.map_seq]
    exact congrArg _ (hp i)
  · intro i
    rw [← Bench.Eye.map_seq, ← Bench.Eye.map_seq]
    exact congrArg _ (hq i)


def DuoAt (L : Lens e U e') (P : AF.Pairs L.E L.E)
    (x : L.Cross X X') (y : L.Cross Y Y') (z : L.Cross Z Z')
    (f g : ∀ i, (B' i).Arr (X' i) (Y' i)) : Prop :=
  L.Duo P (L.tensor z x) (L.tensor z y)
    (fun i => (B' i).A.wl _ (f i)) (fun i => (B' i).A.wl _ (g i))

theorem DuoAt.change
    (h : L.DuoAt P x y z f g) {a c p q} (ha : c ≫ₐ a = aid _)
    (s : L.Sail z v a p q)
    (pf : ∀ i, (B' i).A.Commute (p i) (f i))
    (qf : ∀ i, (B' i).A.Commute (q i) (f i))
    (pg : ∀ i, (B' i).A.Commute (p i) (g i))
    (qg : ∀ i, (B' i).A.Commute (q i) (g i)) :
    L.DuoAt P x y v f g := by
  have u := P.seq (P.map (e.map (B.A.wr c X))) (P.seq h (P.map (e.map (B.A.wr a Y))))
  rw [← s.dawn_wl pf qf, ← s.dawn_wl pg qg] at u
  simpa only [← Mor.seq_assoc, ← AF.map_seq, ← Bench.Eye.map_seq,
    ← Active.wr_seq, ha, Active.wr_aid, Bench.Eye.map_aid, AF.map_aid,
    Mor.aid_seq] using! u

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications
