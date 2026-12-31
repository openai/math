module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyPass
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Slot placement and gate actions at limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

variable {I : Type} [Weather I]

variable {A : I → Stage} {X : Obj A}

def Obj.slot (X : Obj A) (n : ℕ) : Obj A where
  E i := copies (Words (A i).L n) (X.E i)
  pos := by
    filter_upwards [X.pos] with i h
    rw [copies.len_eq]
    exact mul_pos (by exact_mod_cast Nat.card_pos) h

abbrev Flag (X : Obj A) (n : ℕ) := Score (X.slot n).Lat

abbrev WSeq (X : Obj A) (n : ℕ) :=
  ∀ i, WordScore (A i).L n (X.E i)

variable {n m k : ℕ}

def slotArrow (X : Obj A) (e : Fin n ↪ Fin m) : Arrow (X.slot n) (X.slot m) where
  hom i := Sb.tileHom (X.E i) (places e).cut

def gateArrow (X : Obj A) (g : ∀ i, Gate (A i).L n) : Arrow (X.slot n) (X.slot n) where
  hom i := ((g i).iso (X.E i)).rankHom

def up (e : Fin n ↪ Fin m) (F : Flag X n) : Flag X m :=
  (slotArrow X e).lift.mapScore F

def act (g : ∀ i, Gate (A i).L n) (F : Flag X n) : Flag X n :=
  (gateArrow X g).lift.mapScore F

variable {F G : Flag X n} {f : WSeq X n}
  (e : Fin n ↪ Fin m) (g : ∀ i, Gate (A i).L n)

theorem Pass.up_slots (h : Pass f F) :
    Pass (fun i => place e (f i)) (up e F) :=
  h.arrow (slotArrow X e)

theorem Strong.up_slots (h : Strong f F) :
    Strong (fun i => place e (f i)) (up e F) :=
  h.arrow (slotArrow X e)

theorem Pass.gates (h : Pass f F) :
    Pass (fun i => (g i).act (f i)) (act g F) :=
  h.arrow (gateArrow X g)

theorem Strong.gates (h : Strong f F) :
    Strong (fun i => (g i).act (f i)) (act g F) :=
  h.arrow (gateArrow X g)

set_option backward.isDefEq.respectTransparency.types false in
theorem up_trans (e' : Fin m ↪ Fin k) (h : F.L2) :
    up e' (up e F) = up (e.trans e') F := by
  obtain ⟨f,hf,_⟩ := strong_some h
  have p := (hf.up_slots (e.trans e')).pass.has
  simp_rw [place_trans] at p
  exact ((hf.up_slots e).up_slots e').pass.has.unique p

set_option backward.isDefEq.respectTransparency.types false in
theorem act_shuffles (p : Equiv.Perm (Fin n)) (h : F.L2) :
    act (fun i => shuffles (A i).L n p) F = up p.toEmbedding F := by
  obtain ⟨f,hf,_⟩ := strong_some h
  have h1 := (hf.gates (fun i => shuffles (A i).L n p)).pass.has
  simp_rw [shuffles_act] at h1
  exact h1.unique (hf.up_slots _).pass.has

theorem l2_up (h : F.L2) : (up e F).L2 := h.mapScore _

variable (F G)

@[simp] theorem law_up : (up e F).law = F.law := by simp [up]

@[simp] theorem pair_up : (up e F).pair (up e G) = F.pair G := by simp [up]

theorem up_add : up e (F+G) = up e F + up e G := RankHom.mapScore_add ..

theorem up_scale (s : ℝ) : up e (F.scale s) = (up e F).scale s :=
  RankHom.mapScore_scale ..

/-- Exact family, on the slots of one auxiliary. -/
structure Family (X : Obj A) where
  flag : ∀ n, Flag X n
  lp : ∀ n, (flag n).L2
  growth : ∃ H : ℝ, ∀ n, (flag n).pair (flag n) ≤ n * H
  fixed : ∀ n (g : ∀ i, Gate (A i).L n),
    (∀ᶠ i in (skyU I).f, (A i).Request (g i)) → act g (flag n) = flag n
  add : ∀ n m, up (Fin.castAddEmb m) (flag n) +
      up (Fin.natAddEmb n) (flag m) = flag (n+m)

namespace Family

variable (P : Family X)

def left (n m : ℕ) := up (Fin.castAddEmb m) (P.flag n)

def right (n m : ℕ) := up (Fin.natAddEmb n) (P.flag m)

theorem plus (n m : ℕ) : P.left n m + P.right n m = P.flag (n+m) := P.add n m
theorem lp_left (n m : ℕ) : (P.left n m).L2 := l2_up _ (P.lp _)
theorem lp_right (n m : ℕ) : (P.right n m).L2 := l2_up _ (P.lp _)

theorem symmetry (p : Equiv.Perm (Fin n)) : up p.toEmbedding (P.flag n) = P.flag n := by
  rw [← act_shuffles p (P.lp _)]
  exact P.fixed _ _ (.of_forall fun _ => .inr ⟨p,rfl⟩)

theorem sub_pair_same (e e' : Fin n ↪ Fin m) :
    (up e (P.flag n)).pair (P.flag m) = (up e' (P.flag n)).pair (P.flag m) := by
  obtain ⟨p,rfl⟩ := exists_shuffle e e'
  rw [← up_trans e _ (P.lp _), ← pair_up _ _ p.toEmbedding, P.symmetry]

end Family

end OAI.NumberTheory.Langlands.Separation.FlagSky
