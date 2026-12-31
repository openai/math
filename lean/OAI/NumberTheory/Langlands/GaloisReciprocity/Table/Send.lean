module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Apex
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Band
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event.Cluster

/-!
# Wheel-to-pair zero transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter ArithmeticIntersections.Packet

variable {t : Terrain} {D : Series t}

namespace Series.Matches

variable (m : D.Matches)

/-- Uniform wheel representative also traveling through bridge. -/
def Sends (x : (p : ℕ → t.good) → D.wheel p) (u : m.ambient) : Prop :=
  ∃ y : (i : ℕ) → ((D.d i).roll.pred Mat.one),
    (∀ p, D.z.see (fun i => y i (p i)) = x p) ∧
    D.z.see (fun i => (m.q i).bridge (y i)) = u

lemma low_sf (z : D.S) :
    m.Sends (fun p => D.read p 0 z) (m.low (D.sf z)) := by
  obtain ⟨x,rfl⟩ := D.z.exists_rep z
  exact ⟨fun i p => (D.d i).read p 0 (x i),fun _ => rfl,
    congrArg D.z.see (funext fun i => ((m.q i).low_sf _).symm)⟩

lemma high_sf (z : D.S) :
    m.Sends (fun p => D.read p 1 z) (m.high (D.sf z)) := by
  obtain ⟨x,rfl⟩ := D.z.exists_rep z
  exact ⟨fun i p => (D.d i).read p 1 (x i),fun _ => rfl,
    congrArg D.z.see (funext fun i => ((m.q i).high_sf _).symm)⟩

variable {m} {x y : (p : ℕ → t.good) → D.wheel p} {u v : m.ambient}

lemma Sends.inf (f : m.Sends x u) (g : m.Sends y v) :
    m.Sends (fun p => x p ⊓ y p) (u ⊓ v) := by
  obtain ⟨a,h,rfl⟩ := f
  obtain ⟨b,k,rfl⟩ := g
  exact ⟨fun i => a i ⊓ b i,fun p => by dsimp only; rw [← h, ← k]; rfl,
    congrArg D.z.see (funext fun i => (m.q i).bridge.app_inf ..)⟩

lemma Sends.sup (f : m.Sends x u) (g : m.Sends y v) :
    m.Sends (fun p => x p ⊔ y p) (u ⊔ v) := by
  obtain ⟨a,h,rfl⟩ := f
  obtain ⟨b,k,rfl⟩ := g
  exact ⟨fun i => a i ⊔ b i,fun p => by dsimp only; rw [← h, ← k]; rfl,
    congrArg D.z.see (funext fun i => (m.q i).bridge.app_sup ..)⟩

lemma Sends.vanish (f : m.Sends x u) (n : ∀ p, x p = ⊥) : u = ⊥ := by
  obtain ⟨a,h,rfl⟩ := f
  have pick (i) : ∃ p, rk ((m.q i).bridge (a i)) ≤ rk (a i p) + rk (a i p) := by
    by_contra! b
    obtain ⟨p,memb⟩ := (show t.good.Infinite by simpa using t.good_cofinite.infinite_compl).nonempty
    have u := b ⟨p,memb⟩
    have k := (m.q i).bound (a i) (rk ((m.q i).bridge (a i))/2) (fun p => by linarith [b p])
    linarith [rk_nonneg (a i ⟨p,memb⟩)]
  choose p b using pick
  have z := (Zoom.see_eq_bot _).mp ((h p).trans (n p))
  exact (Zoom.see_eq_bot _).mpr ((z.add z).mono (Eventually.of_forall fun i =>
    ⟨rk_nonneg _,b i⟩))

end Series.Matches

lemma Event.split_yes {L : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    (e f : Event L) :
    e.Splits f.yes ↔ (((f.yes ⊔ e.no) ⊓ e.yes) ⊔ f.yes) ⊓ f.no = ⊥ := by
  rw [Event.splits_iff]
  exact (Event.proj_dead (e:=fᶜ)).symm

namespace Apex

variable (a : Apex D) (m : D.Matches)

variable {A B : Type}

/-- Strong label on wheels. -/
def atWheel (r : Label a.S A) p j := r.push (a.read p j).toBoundedLatticeHom

def localLabel (r : Label a.S A) := r.push a.lift.toBoundedLatticeHom

def atLow (r : Label a.S A) := (a.localLabel r).push (a.pair m).lo

def atHigh (r : Label a.S A) := (a.localLabel r).push (a.pair m).hi

lemma send_low (r : Label a.S A) (s) :
    m.Sends (fun p => ((a.atWheel r p 0).cell s).val) ((a.atLow m r).cell s).val :=
  m.low_sf (r.cell s).val

lemma send_high (r : Label a.S A) (s) :
    m.Sends (fun p => ((a.atWheel r p 1).cell s).val) ((a.atHigh m r).cell s).val :=
  m.high_sf (r.cell s).val

variable {a} {r : Label a.S A} {u : Label a.S B}

lemma cross (h : ∀ p, (a.atWheel r p 1).Comm (a.atWheel u p 0)) :
    (a.atHigh m r).Comm (a.atLow m u) := by
  intro t s
  refine (Event.split_yes _ ((a.atLow m u).ev t)).mpr ?_
  apply Subtype.ext
  have y := a.send_low m u t
  exact ((((y.sup (a.send_high m r sᶜ)).inf (a.send_high m r s)).sup y).inf
    (a.send_low m u tᶜ)).vanish (fun p => congrArg Subtype.val
      ((Event.split_yes _ ((a.atWheel u p 0).ev t)).mp (h p t s)))

lemma diagonal (h : ∀ p, (a.atWheel r p 1).Comm (a.atWheel r p 0)) :
    (a.pair m).Diagonal (a.localLabel r) := cross m h

end Apex

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
