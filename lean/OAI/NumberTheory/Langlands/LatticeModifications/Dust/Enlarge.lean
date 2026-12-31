module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Emit
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.DustCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter
public import OAI.NumberTheory.Langlands.BiproWhisker
import OAI.NumberTheory.Langlands.MeterBasic

/-!
# Padding carriers and matrix problems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

open Supply

namespace Problem

variable {N : Ac.{0}} [Tensor N] {V E : Type} [Finite V] [Finite E]
variable {P Q : Problem N V E} {Z : N}

def expand {A B : V → N} (f : ∀ i, Mor (A i ⊗ₒ Z) (B i)) :
    Mor (bipro A ⊗ₒ Z) (bipro B) :=
  (bipro.wrIso ..).hom ≫ₐ bipro.map f

lemma expand_proj {A B : V → N} (f : ∀ i, Mor (A i ⊗ₒ Z) (B i)) (i) :
    expand f ≫ₐ bipro.proj _ i = bipro.proj _ i ▷ₐ Z ≫ₐ f i := by
  rw [expand, Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, bipro.wrIso_hom_proj]

lemma expand_iso {A B : V → N} {f : ∀ i, Mor (A i ⊗ₒ Z) (B i)}
    (h : ∀ i, (f i).IsIso) : (expand f).IsIso :=
  (bipro.wrIso ..).hom_isIso.seq (bipro.iso fun i => (h i).iso).hom_isIso

variable {f : ∀ i, Mor (P.X i ⊗ₒ Z) (Q.X i)}
  {g : ∀ e, Mor (P.Y e ⊗ₒ Z) (Q.Y e)}

/-- Projector prefix to allow differing source syntax. To prove
when sources defeq, one typically applies congrArg (prefix ≫ₐ ·). -/
def Coupled (P Q : Problem N V E) (f : ∀ i, Mor (P.X i ⊗ₒ Z) (Q.X i))
    (g : ∀ e, Mor (P.Y e ⊗ₒ Z) (Q.Y e)) : Prop :=
  ∀ e k, bipro.proj P.X _ ▷ₐ Z ≫ₐ f _ ≫ₐ Q.leg e k =
    bipro.proj P.X _ ▷ₐ Z ≫ₐ P.leg e k ▷ₐ Z ≫ₐ g e

lemma Coupled.d (h : Coupled P Q f g) :
    expand f ≫ₐ Q.d = P.d ▷ₐ Z ≫ₐ expand g := by
  have leg (e) (k) :
      expand f ≫ₐ bipro.proj _ _ ≫ₐ Q.leg e k =
        bipro.proj P.X _ ▷ₐ Z ≫ₐ P.leg e k ▷ₐ Z ≫ₐ g e := by
    rw [← Mor.seq_assoc, expand_proj, Mor.seq_assoc]
    exact h e k
  have sub {A B : N} (a b : Mor A B) :
      (a - b) ▷ₐ Z = a ▷ₐ Z - b ▷ₐ Z := (tRight Z).map_sub a b
  apply bipro.ext_in
  intro e
  rw [Mor.seq_assoc, d_proj, Mor.seq_sub, leg, leg, Mor.seq_assoc, expand_proj,
    ← Mor.seq_assoc (P.d ▷ₐ Z), ← wr_seq, d_proj, sub, Mor.sub_seq]
  simp only [wr_seq, Mor.seq_assoc]

lemma Coupled.null_eq (h : Coupled P Q f g) {p : Cost N} (c : p.Meter)
    (hf : ∀ i, (f i).IsIso) (hg : ∀ e, (g e).IsIso) :
    Q.null p = P.null p * p.rank Z := by
  rw [null, null, ← c.loss_wr, Cost.loss, Cost.loss,
    c.cost_square (expand_iso hf) (expand_iso hg) h.d.symm,
    c.rank_iso (expand_iso hf).iso]

end Problem

namespace Mill.Valid
variable {α : Type} {N : Ac.{0}} [Tensor N]
variable {m : Mill N α}
variable {F A B C D i j : Finset α} {G H J : Finset (Finset α)}
variable [DecidableEq α] (v : m.Valid F) {K : Finset (Finset α)} {p : Cost N}
include v

lemma enlarge_coupled (A) (gh : CatWords G H J) (hJ : J ⊆ F.powerset) (s : K ⊆ G) :
    Problem.Coupled (m.problem A G K) (m.problem A J K)
      (fun _ => m.enlarge A G H J) (fun e => m.enlarge (A ∪ e.j) G H J) := by
  intro e k
  exact congrArg (_ ≫ₐ ·) (v.emit_enlarge A (A ∪ e.j) gh hJ (s e.mates.mem) k)

lemma null_extend (c : p.Meter) (l : m.Light p.rank F)
    (A) (s : G ⊆ H) (t : H ⊆ J) (hJ : J ⊆ F.powerset) :
    (m.problem A H G).null p = (m.problem A J G).null p := by
  have cat := cat_sdiff t
  rw [(v.enlarge_coupled A cat hJ s).null_eq c
    (fun _ => v.enlarge_iso _ cat hJ) (fun _ => v.enlarge_iso _ cat hJ),
    l _ (cat.right.trans hJ), mul_one]

variable {ι : Type} [Finite ι]

lemma enlarge_square (A) (z : ι → Finset α) (gh : CatWords G H J)
    (hJ : J ⊆ F.powerset) (s : ∀ a, z a ∈ G) :
    Problem.Coupled (m.square A G z) (m.square A J z)
      (fun a => m.enlarge (A ∪ z a) G H J)
      (fun e => m.enlarge (A ∪ z e.lo ∪ z e.hi) G H J) := by
  intro e k
  exact congrArg (_ ≫ₐ ·)
    (v.emit_enlarge _ _ gh hJ (s (e.src (!k))) false)

lemma square_null_extend (c : p.Meter) (l : m.Light p.rank F)
    (A) (z : ι → Finset α) (s : ∀ a, z a ∈ H) (t : H ⊆ J) (hJ : J ⊆ F.powerset) :
    (m.square A H z).null p = (m.square A J z).null p := by
  have cat := cat_sdiff t
  rw [(v.enlarge_square A z cat hJ s).null_eq c
    (fun _ => v.enlarge_iso _ cat hJ) (fun _ => v.enlarge_iso _ cat hJ),
    l _ (cat.right.trans hJ), mul_one]

end Mill.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
