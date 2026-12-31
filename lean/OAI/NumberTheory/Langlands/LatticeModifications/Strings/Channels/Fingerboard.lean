module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Channels
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Changing channels

A channel presentation is a biproduct, with API here for the
idempotents/channels under transport in either the big carrier
or the common core.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings.Channels

open CategoryTheory.Langlands

open scoped Ac

variable {N M : Ac.{0}} {Y Y' C D E G : N} {r : ℕ+}

abbrev carrier (r : ℕ+) (C : N) : N := bipro (fun _ : Fin r => C)

/-- Channel structure on the canonical biproduct. -/
def canonical (r : ℕ+) (C : N) : Channels r C (carrier r C) where
  inl := bipro.incl _
  proj := bipro.proj _
  inl_proj i j := by
    split
    · subst j; exact bipro.incl_proj _ _
    · exact bipro.incl_proj_ne _ ‹_›
  total := bipro.total _

theorem unique (i j : Fin (1 : ℕ+)) : i = j := Subsingleton.elim (α := Fin 1) i j

/-- Trivial channels. -/
def unit (C : N) : Channels 1 C C where
  inl _ := aid _
  proj _ := aid _
  inl_proj i j := by
    rw [ite_eq_left (unique i j), Mor.aid_seq]
  total := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _), Mor.aid_seq]
    exact fun i _ h => (h (unique _ _)).elim

variable (c : Channels r C E)

theorem sum_e : ∑ i, c.e i = aid E := c.total

theorem inl_self (i) : c.inl i ≫ₐ c.e i = c.inl i := by
  rw [e, ← Mor.seq_assoc, c.inl_proj, ite_eq_left rfl, Mor.aid_seq]

theorem idem (i) : c.e i ≫ₐ c.e i = c.e i := by
  rw [show c.e i ≫ₐ _ = c.proj i ≫ₐ _ from Mor.seq_assoc .., inl_self]
  rfl

theorem orthog {i j} (h : i ≠ j) : c.e i ≫ₐ c.e j = 0 := by
  rw [e, e, Mor.seq_assoc, ← Mor.seq_assoc (c.inl i), c.inl_proj, ite_eq_right h]
  simp

theorem ext_out {f g : Mor E G}
    (h : ∀ i, c.inl i ≫ₐ f = c.inl i ≫ₐ g) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← c.total]
  simp only [Mor.sum_seq, Mor.seq_assoc, h]

/-- Identification as biproduct. -/
def iso : IsoA E (carrier r C) :=
  have pin : ∀ i, c.inl i ≫ₐ bipro.lift c.proj = bipro.incl (fun _ => C) i := by
    intro i
    apply bipro.ext_in
    intro j
    rw [Mor.seq_assoc, bipro.lift_proj, c.inl_proj]
    split
    · subst j; exact (bipro.incl_proj (fun _ => C) i).symm
    · exact (bipro.incl_proj_ne (fun _ => C) ‹_›).symm
  ⟨bipro.lift c.proj, bipro.desc c.inl, by rw [bipro.lift_desc, c.total],
    bipro.ext_out (fun i => by rw [bipro.incl_desc_seq, pin, Mor.seq_aid])⟩

/-- Change of carrier. -/
def carry (g : IsoA E G) : Channels r C G where
  inl i := c.inl i ≫ₐ g.hom
  proj i := g.inv ≫ₐ c.proj i
  inl_proj i j := by rw [Mor.seq_assoc, g.hom_inv_seq, c.inl_proj]
  total := by
    have h := congrArg (fun f => g.inv ≫ₐ f ≫ₐ g.hom) c.total
    simpa [Mor.seq_sum, Mor.sum_seq] using h

theorem e_carry (g : IsoA E G) (i) :
    (c.carry g).e i = g.inv ≫ₐ c.e i ≫ₐ g.hom := by
  simp [carry, e]

/-- Core change. -/
def coreChange (g : IsoA C D) : Channels r D E where
  inl i := g.inv ≫ₐ c.inl i
  proj i := c.proj i ≫ₐ g.hom
  inl_proj i j := by
    rw [Mor.seq_assoc, raₐ% c.inl_proj]
    split <;> simp
  total := by simp [c.total]

theorem e_coreChange (g : IsoA C D) (i) : (c.coreChange g).e i = c.e i := by
  simp [coreChange, e]

/-- Map. -/
def map (F : AF N M) : Channels r (F C) (F E) where
  inl i := F.map (c.inl i)
  proj i := F.map (c.proj i)
  inl_proj i j := by
    rw [← F.map_seq, c.inl_proj]
    split <;> simp
  total := by simpa using congrArg F.map c.total

theorem e_map (F : AF N M) (i) : (c.map F).e i = F.map (c.e i) :=
  (F.map_seq _ _).symm

variable [Tensor N]

def pad (G : N) : Channels r (C ⊗ₒ G) (E ⊗ₒ G) := c.map (tRight G)

theorem e_pad (G : N) (i) : (c.pad G).e i = c.e i ▷ₐ G := c.e_map _ _


open RotorSet (Carries)

variable {c}
variable {u v : Mor E (Y ⊗ₒ E)} {x : Option (Fin r) → Mor C (Y ⊗ₒ C)}

theorem Code.carry (h : c.Code u v x) (g : IsoA E G)
    {u' v'} (a : Carries g.hom u u') (b : Carries g.hom v v') :
    (c.carry g).Code u' v' x where
  base i := by
    rw [Channels.carry]
    dsimp
    rw [Mor.seq_assoc, a, raₐ% h.base, wl_seq]
  row i := by
    rw [Channels.carry]
    dsimp
    rw [Mor.seq_assoc, b, raₐ% h.row, wl_seq]

theorem Code.pad (h : c.Code u v x) (G : N) :
    (c.pad G).Code (RotorSet.pad u G) (RotorSet.pad v G) (fun i => RotorSet.pad (x i) G) where
  base i := by
    unfold RotorSet.pad
    change c.inl i ▷ₐ _ ≫ₐ _ = _
    rw [← raₐ% wr_seq, h.base, raₐ% wr_seq, tAssoc_nat₂, Mor.seq_assoc]
    rfl
  row i := by
    unfold RotorSet.pad
    change c.inl i ▷ₐ _ ≫ₐ _ = _
    rw [← raₐ% wr_seq, h.row, raₐ% wr_seq, tAssoc_nat₂, Mor.seq_assoc]
    rfl

theorem Code.post (h : c.Code u v x) (f : Mor Y Y') :
    c.Code (u ≫ₐ f ▷ₐ _) (v ≫ₐ f ▷ₐ _) (fun i => x i ≫ₐ f ▷ₐ _) where
  base i := by rw [raₐ% h.base, wl_seq_wr, Mor.seq_assoc, wr_seq_wl]
  row i := by rw [raₐ% h.row, wl_seq_wr, Mor.seq_assoc, wr_seq_wl]

theorem Code.coreChange (h : c.Code u v x) (g : IsoA C D)
    {y : Option (Fin r) → Mor D (Y ⊗ₒ D)} (a : ∀ i, Carries g.hom (x i) (y i)) :
    (c.coreChange g).Code u v y := by
  constructor
  · intro i
    rw [Channels.coreChange]
    dsimp
    apply g.hom_isIso.cancel_left.mp
    rw [Mor.seq_assoc, g.hom_inv_seq, h.base]
    unfold Carries at a
    rw [raₐ% a, ← wl_seq, g.hom_inv_seq]
  · intro i
    rw [Channels.coreChange]
    dsimp
    apply g.hom_isIso.cancel_left.mp
    rw [Mor.seq_assoc, g.hom_inv_seq, h.row]
    unfold Carries at a
    rw [raₐ% a, ← wl_seq, g.hom_inv_seq]


variable [Tensor M] (F : STFun N M)

/-- Apply a strong tensor functor to one multiplier. -/
def tune (u : Mor E (Y ⊗ₒ E)) : Mor (F E) (F Y ⊗ₒ F E) :=
  F.map u ≫ₐ (F.mul Y E).inv

theorem tune_mul (u : Mor E (Y ⊗ₒ E)) :
    tune F u ≫ₐ (F.mul _ _).hom = F.map u := by simp [tune]

theorem tune_post (u : Mor E (Y ⊗ₒ E)) (f : Mor Y Y') :
    tune F (u ≫ₐ f ▷ₐ _) = tune F u ≫ₐ F.map f ▷ₐ _ := by
  apply (F.mul Y' E).hom_isIso.cancel_right.mp
  rw [tune_mul, Mor.seq_assoc, F.mul_nat_right, raₐ% tune_mul, F.map_seq]

theorem carries_post {u' : Mor G (Y ⊗ₒ G)} {g : Mor E G} (h : Carries g u u') (f : Mor Y Y') :
    Carries g (u ≫ₐ f ▷ₐ _) (u' ≫ₐ f ▷ₐ _) := by
  unfold Carries at *
  rw [raₐ% h, wl_seq_wr, Mor.seq_assoc, wr_seq_wl]

theorem carries_inv {u' : Mor G (Y ⊗ₒ G)} {g : IsoA E G} (h : Carries g.hom u u') :
    Carries g.inv u' u :=
  h.cancel g.hom_isIso (by rw [g.hom_inv]; exact RotorSet.carries_aid _)

theorem pad_post (u : Mor E (Y ⊗ₒ E)) (f : Mor Y Y') (G : N) :
    RotorSet.pad (u ≫ₐ f ▷ₐ _) G = RotorSet.pad u G ≫ₐ f ▷ₐ _ := by
  simp only [RotorSet.pad, wr_seq, Mor.seq_assoc, tAssoc_nat₁]

theorem tune_pad (u : Mor E (Y ⊗ₒ E)) (G : N) :
    Carries (F.mul E G).inv (tune F (RotorSet.pad u G))
      (RotorSet.pad (tune F u) (F G)) := by
  apply carries_inv
  unfold Carries
  apply (F.mul Y (E ⊗ₒ G)).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, tune_mul]
  simp only [RotorSet.pad, Mor.seq_assoc, F.map_seq]
  rw [← F.assoc, ← raₐ% wr_seq, tune_mul, raₐ% F.mul_nat_right]

theorem Code.map (h : c.Code u v x) :
    (c.map F.toAF).Code (tune F u) (tune F v) (fun i => tune F (x i)) := by
  constructor
  · intro i
    apply (F.mul Y E).hom_isIso.cancel_right.mp
    dsimp [Channels.map]
    rw [Mor.seq_assoc, Mor.seq_assoc, tune_mul, F.mul_nat_left,
      raₐ% tune_mul, ← F.map_seq, h.base, F.map_seq]
  · intro i
    apply (F.mul Y E).hom_isIso.cancel_right.mp
    dsimp [Channels.map]
    rw [Mor.seq_assoc, Mor.seq_assoc, tune_mul, F.mul_nat_left,
      raₐ% tune_mul, ← F.map_seq, h.row, F.map_seq]

end OAI.NumberTheory.Langlands.LatticeModifications.Strings.Channels
