module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Atlas.Receive
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bridge.BridgeChamber
import OAI.NumberTheory.Langlands.Biscore.BiscoreOps

/-!
# Printing a chamber into a desk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Packet

variable {t : Terrain} {A : Arith} {P : PrimePlaces A} {l : ℝ} {T : ETape P l}

namespace Atlas
variable {L : Page t l → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)]
variable {R : Type} [CommRing R] {k : ℕ}
variable (a : Atlas T L)

/-- Both sides readable at a given palette level (typically Weak, Sharp or LitUp). -/
structure Ready (w : (∀ i, L i) → Prop) (M : ∀ i, Biscore (L i)) (v : ℝ) : Prop where
  bell (i) : Bell (M i).pos v
  pos (z) : w (fun i => (M i).pos.ge z)
  neg (z) : w (fun i => (M i).neg.ge z)

/-- Switch test before export. Applied to nondegenerate Gaussian rows,
so we can stick to closed-cut thresholds here. -/
structure Wired (p : t.good) (n : ℤ) (M N : ∀ i, Biscore (L i)) : Prop where
  compl (z i) : IsCompl ((M i).pos.ge z) ((M i).neg.ge (-z))
  pos (z y) :
    a.Splits p n (fun i => (M i).pos.ge z) (fun i => (M i).neg.ge (-z))
      (fun i => (N i).pos.ge y)
  neg (z y) :
    a.Splits p n (fun i => (M i).pos.ge z) (fun i => (M i).neg.ge (-z))
      (fun i => (N i).neg.ge y)

/-- Chamber package at one shear. -/
structure Print (c : Nat.Primes → ℤ → R) (r : ℝ)
    (C : ∀ i, Chamber R k (L i)) : Prop where
  sound (i) : (C i).Sound r 1
  H : Ready a.LitUp (fun i => (C i).H) r
  X (U) : Ready a.LitUp (fun i => (C i).X U) (nlen R U)
  D (x u h) : Ready a.Sharp (fun i => (C i).D x u h) 1
  F : Ready a.Weak (fun i => (C i).F) 1
  wire (p : t.good) (n x h) :
    a.Wired p n (fun i => (C i).D x (c p n) h) (fun i => (C i).F)

/-- Chamber packet with shifted snapshots. -/
def Batch (c : Nat.Primes → ℤ → R) (r : ℝ) (k : ℕ) : Prop :=
  ∃ C : ∀ i, Chamber R k (L i), a.Print c r C ∧ (∀ i, (C i).Seed r 1) ∧
    ∀ v, ∃ C', a.Print c r C' ∧ ∀ i, (C i).Snap (C' i) v

namespace Importer
variable {a} {d : Desk t} (u : a.Importer d)
variable {M N : ∀ i, Biscore (L i)} {x y : Biscore d.F.Single} {v : ℝ}

omit [∀ i, CutOK (L i)] in
lemma top_eq (a : Atlas T L) (d : Desk t) (i) :
    rk (⊤ : d.F.Single) = rk (⊤ : L i) := by rw [a.unit, d.F.rk_top_one]

lemma key (h : Ready a.Weak M v) :
    ∃ x, u.toBridge.Keys M x :=
  Bridge.keys (top_eq a d) M h.bell
    (fun z => u.weak (h.pos z)) (fun z => u.weak (h.neg z))

lemma lit (h : Ready a.LitUp M v) :
    ∃ x, u.toBridge.Keys M x ∧ FlatKey d x := by
  obtain ⟨x,k⟩ := u.key (M:=M) ⟨h.bell, fun z => (h.pos z).weak, fun z => (h.neg z).weak⟩
  refine ⟨x,k,?_⟩
  rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
  · exact u.horiz (k.pos z) (h.pos z)
  · exact u.horiz (k.neg z) (h.neg z)

lemma sharp (h : Ready a.Sharp M v) :
    ∃ x, u.toBridge.Keys M x ∧ StrongKey d x := by
  obtain ⟨x,k⟩ := u.key (M:=M) ⟨h.bell, fun z => (h.pos z).weak, fun z => (h.neg z).weak⟩
  refine ⟨x,k,?_⟩
  rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
  · exact u.strong (k.pos z) (h.pos z)
  · exact u.strong (k.neg z) (h.neg z)

lemma wired {p n} (k : u.toBridge.Keys M x) (m : u.toBridge.Keys N y)
    (h : a.Wired p n M N) :
    Connects d p n x y := by
  intro b hb z
  have c := x.isCompl z
  have e : x.neg.ge (-z) = x.neg.gt (-z) := by
    have e : x.pos.ge z ⊓ x.neg.ge (-z) = ⊥ :=
      le_bot_iff.mp (u.le (u.inf (k.pos _) (k.neg _)) u.bot (fun i => (h.compl z i).inf_eq_bot.le))
    have m := sup_inf_assoc_of_le (x.pos.ge z) (x.neg.gt_le_ge (-z))
    rwa [c.symm.sup_eq_top, top_inf_eq, e, sup_bot_eq] at m
  rw [← e] at c ⊢
  rcases hb with (⟨w,rfl⟩|⟨w,rfl⟩)
  · exact u.splits (k.pos _) (k.neg _) (m.pos _) (h.pos z w) c
  · exact u.splits (k.pos _) (k.neg _) (m.neg _) (h.neg z w) c

variable {c : Nat.Primes → ℤ → R} {r : ℝ}

lemma load_print {C : ∀ i, Chamber R k (L i)} (h : a.Print c r C) :
    ∃ D, u.toBridge.Rooms C D ∧ D.Sound r 1 ∧ D.Play d c := by
  obtain ⟨H,hH,gH⟩ := u.lit h.H
  choose X hX gX using fun M => u.lit (h.X M)
  choose D hD gD using fun i j k => u.sharp (h.D i j k)
  obtain ⟨F,hF⟩ := u.key h.F
  have m : u.toBridge.Rooms C ⟨H,X,D,F⟩ := ⟨hH,hX,hD,hF⟩
  exact ⟨_,m,m.sound (top_eq a d) h.sound,gH,gX,gD,fun _ _ _ _ =>
    u.wired (hD ..) hF (h.wire ..)⟩

include u in
lemma load (h : a.Batch c r k) :
    ∃ D : Chamber R k _, D.Loaded d c r := by
  obtain ⟨_,C,seed,snap⟩ := h
  obtain ⟨D,m,s,p⟩ := u.load_print C
  refine ⟨D,s,m.seed (top_eq a d) seed,p,fun v => ?_⟩
  obtain ⟨_,C',e⟩ := snap v
  obtain ⟨D',m',s',p'⟩ := u.load_print C'
  exact ⟨D',m.snap m' e,s',p'⟩

end Importer
end Atlas

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
