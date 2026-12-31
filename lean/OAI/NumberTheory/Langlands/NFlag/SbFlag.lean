module

public import OAI.NumberTheory.Langlands.NFlag.NFlag
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Natural flags on objects in an abelian category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {X Y Z : C} {n : ℕ}

/-- Transport by an additive functor. -/
def transport (F : NFlag n (Sb X)) (A : AF C D) : NFlag n (Sb (A X)) :=
  F.map A.sub A.sub_mono A.sub_top A.sub_bot

/-- Projection through an epimorphism. -/
def push (F : NFlag n (Sb X)) {f : Mor X Y} (hf : f.Epic) : NFlag n (Sb Y) :=
  F.map f.push f.push_mono (f.push_top.trans hf.range) f.push_bot

/-- Restriction to a subobject. -/
def pull (F : NFlag n (Sb Y)) {f : Mor X Y} (hf : f.Monic) : NFlag n (Sb X) :=
  F.map f.pull f.pull_mono f.pull_top (f.pull_bot.trans hf.ker)

def along (F : NFlag n (Sb X)) (e : IsoA X Y) : NFlag n (Sb Y) :=
  F.push e.hom_epic

/-- An arrow has score loss at most k. -/
def Loss (f : Mor X Y) (F : NFlag n (Sb X)) (G : NFlag n (Sb Y)) (k : ℕ) : Prop :=
  ∀ i, f.Sends (F.ge (i+k)) (G.ge i)

variable (F : NFlag n (Sb X)) (G : NFlag n (Sb Y))

@[simp] theorem ge_transport (A : AF C D) (i) : (F.transport A).ge i = A.sub (F.ge i) :=
  rfl

@[simp] theorem ge_push {f : Mor X Y} (hf : f.Epic) (i) :
    (F.push hf).ge i = f.push (F.ge i) := rfl

@[simp] theorem ge_pull {f : Mor X Y} (hf : f.Monic) (i) :
    (G.pull hf).ge i = f.pull (G.ge i) := rfl

@[simp] theorem ge_along (e : IsoA X Y) (i) :
    (F.along e).ge i = e.hom.push (F.ge i) := rfl

theorem loss_id (k : ℕ) : Loss (aid X) F F k :=
  fun _ => Mor.sends_aid_iff.mpr (F.anti (Nat.le_add_right ..))

theorem loss_zero (k : ℕ) : Loss 0 F G k :=
  fun _ _ _ => by rw [Mor.zero_apply]; exact Sb.zero_mem _

theorem push_zero {f : Mor X Y} (hf : f.Epic) : Loss f F (F.push hf) 0 :=
  fun _ => Mor.sends_iff_push.mpr le_rfl

theorem pull_zero {f : Mor X Y} (hf : f.Monic) : Loss f (G.pull hf) G 0 :=
  fun _ => Mor.sends_iff_pull.mpr le_rfl

theorem along_zero (e : IsoA X Y) : Loss e.hom F (F.along e) 0 := F.push_zero _

theorem along_inv_zero (e : IsoA X Y) : Loss e.inv (F.along e) F 0 := by
  intro i
  rw [Mor.sends_iff_push, ge_along, ← Mor.seq_push, e.hom_inv, Mor.aid_push, Nat.add_zero]

namespace Loss

variable {F G} {f f' : Mor X Y} {k k' : ℕ}

theorem mono (h : Loss f F G k) (hk : k ≤ k') : Loss f F G k' :=
  fun i _ hx => h i ((F.anti (Nat.add_le_add_left hk i)) hx)

theorem seq {H : NFlag n (Sb Z)} {g : Mor Y Z}
    (h : Loss f F G k) (h' : Loss g G H k') : Loss (f ≫ₐ g) F H (k+k') := by
  intro i
  rw [Nat.add_comm k, ← Nat.add_assoc]
  exact (h _).seq (h' i)

theorem add (h : Loss f F G k) (h' : Loss f' F G k) : Loss (f+f') F G k :=
  fun i _ hx => by rw [Mor.add_apply]; exact (G.ge i).add_mem (h i hx) (h' i hx)

theorem neg (h : Loss f F G k) : Loss (-f) F G k :=
  fun i _ hx => by rw [Mor.neg_apply]; exact (G.ge i).neg_mem (h i hx)

theorem transport (A : AF C D) (h : Loss f F G k) :
    Loss (A.map f) (F.transport A) (G.transport A) k :=
  fun i => A.map_sends (h i)

theorem of_transport {A : AF C D} (hA : A.Faithful)
    (h : Loss (A.map f) (F.transport A) (G.transport A) k) :
    Loss f F G k :=
  fun i => hA.sends_iff.mp (h i)

variable {X' Y' : C}

theorem push {p : Mor X X'} {q : Mor Y Y'} {g : Mor X' Y'}
    (h : Loss f F G k) (hp : p.Epic) (hq : q.Epic) (e : f ≫ₐ q = p ≫ₐ g) :
    Loss g (F.push hp) (G.push hq) k := by
  intro i
  rw [Mor.sends_iff_push, ge_push, ge_push, ← Mor.seq_push, ← e, Mor.seq_push]
  exact q.push_mono (Mor.sends_iff_push.mp (h i))


theorem pull {a : Mor X' X} {b : Mor Y' Y} {g : Mor X' Y'}
    (h : Loss f F G k) (ha : a.Monic) (hb : b.Monic) (e : a ≫ₐ f = g ≫ₐ b) :
    Loss g (F.pull ha) (G.pull hb) k := by
  intro i
  rw [Mor.sends_iff_pull, ge_pull, ge_pull, ← Mor.seq_pull, ← e, Mor.seq_pull]
  exact a.pull_mono (Mor.sends_iff_pull.mp (h i))

theorem along {g : Mor X' Y'} (h : Loss f F G k) (a : IsoA X X') (b : IsoA Y Y')
    (e : f ≫ₐ b.hom = a.hom ≫ₐ g) :
    Loss g (F.along a) (G.along b) k :=
  h.push _ _ e

end Loss
end OAI.NumberTheory.Langlands.NFlag

