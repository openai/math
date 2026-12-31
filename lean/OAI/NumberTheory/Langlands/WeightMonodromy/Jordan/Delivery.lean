module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Cargo
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Capacity
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Visibility

/-!
# Admission and delivery

* Payload properties and membership.
* Issued → payload admitted at late matching.
* Visibility recovery: if we have full visibility in the vault
  (passive coordinates zero), and body is active, then
  the original visibility requirement holds.
* Paying with upgraded fee.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Combinatorics.Langlands

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run}
variable {T : Tube.{0}} {I : Tags}

namespace Tape.Active

lemma along {A} (h : t.Active (I := I) A) {J} (f : Route J I) :
    t.Active (along f A) := fun _ _ => h _ _

lemma inf {A B : Pack t.pad I} (ha : t.Active A) (hb : t.Active B) :
    t.Active (A ⊓ B) :=
  fun n i x y hx => ⟨ha n i x y hx.1, hb n i x y hx.2⟩

lemma crate {u : t.Rows I} {r}
    (hu : ∀ n i, (t n).Active (u n i)) (hr : 0 ≤ r) :
    t.Active (t.crate u r) := by
  intro n i x y
  rw [t.mem_crate _ hr, t.mem_crate _ hr, dotProduct_add,
    (t n).passive_dot (hu n i), add_zero]
  exact id

end Tape.Active

private lemma mem_inf {J} (s : Finset J) (A : J → Pack t.pad I) (n i x) :
    x ∈ (s.inf A) n i ↔ ∀ j ∈ s, x ∈ A j n i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s _ ih =>
    rw [Finset.inf_insert]
    rw [Finset.forall_mem_insert, ← ih]
    rfl

lemma soft_inf {P : Pad} {J} (s : Finset J) {A : J → Pack P I} (h : ∀ j, Soft (A j)) :
    Soft (s.inf A) :=
  Finset.inf_induction (by rw [← pack_top]; exact soft_pack _)
    (fun _ a _ b => a.inf b) (fun _ _ => h _)

namespace Program
variable {J : Type} [Fintype J]
variable (p : Program t b) (f : Request b J)

lemma mem_payload (n o x) :
    x ∈ p.payload f n o ↔ x ∈ (p.calls n).feasible (t n).red (f n) o := by
  rw [payload, mem_inf]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun j => t.mem_crate (p.proj (f.side j)) (p.radius_nonneg (f.side j))
    n (f.link j n o) x

lemma active_payload : t.Active (p.payload f) :=
  Finset.inf_induction (fun _ _ _ _ _ => trivial)
    (fun _ a _ b => a.inf b) (fun j _ =>
      (Tape.Active.crate (p.proj_active (f.side j)) (p.radius_nonneg _)).along _)

lemma soft_payload : Soft (p.payload f) :=
  soft_inf _ (fun j => (p.soft_shadow (f.side j)).along _)

variable {p} {X : Late T t.pad b} {a : ℕ} {z : Pt T} {ρ : H}

omit [Fintype J] in
lemma Issued.funded_payload (s : p.Issued X a z ρ) : (t.fee a).Funded (f.sheet X) z ρ :=
  s.funded f.base f.late

lemma Issued.payload (s : p.Issued X a z ρ) (mt : X.Matched) :
    (t.fee a).Admits (f.sheet X) z ρ (t.vault (p.payload f)) (p.price J) := by
  classical
  let A j := along (f.link j) (p.shadow (f.side j))
  have soft (j) : Soft (A j) := (p.soft_shadow _).along _
  have hz := s.funded_payload f
  suffices ∀ w : Finset J,
      (t.fee a).Admits (f.sheet X) z ρ (t.vault (w.inf A)) ((w.card+1) * p.cost) by
    rw [price, ← Finset.card_univ]
    exact this _
  intro w
  induction w using Finset.induction with
  | empty =>
    rw [Finset.inf_empty, Tape.vault, top_inf_eq, Finset.card_empty, zero_add, one_mul]
    apply Fee.Admits.mono _ hz (show p.coreCost ≤ p.cost from Nat.le_add_left ..)
    exact s.core.finer hz.bd (X.toRoot _)
  | insert j w hj ih =>
    have ha : (t.fee a).Admits (f.sheet X) z ρ (t.vault (A j)) p.cost :=
      (s.admits _ (f.side_late j)).finer hz.bd
        (X.finer (mt _ _ f.late _ (f.link j) (fun n => (f n).matching j)))
    have hb := ha.inf ih hz (t.soft_vault (soft j)) (t.soft_vault (soft_inf w soft))
    rw [Finset.inf_insert, Finset.card_insert_of_notMem hj, add_mul, one_mul, add_comm _ p.cost]
    convert hb using 1
    unfold Tape.vault
    symm; rw [inf_inf_inf_comm, inf_idem]

end Program

private lemma restore (e : Reel S) (A : Body e.W)
    (ha : ∀ x y, x ∈ A → x + e.passive y ∈ A) :
    covol (Body.subgroup e.base) + covol (A.push e.pref.toAddMonoidHom) ≤
      covol (Body.subgroup e.prefKer + (A ⊓ Body.subgroup e.inner)) := by
  rw [← covol_add_ker (show Function.Surjective e.pref.toAddMonoidHom from e.pref_surjective)]
  let R := Body.subgroup e.base
  let B := Body.subgroup e.prefKer + A
  let D := Body.subgroup e.prefKer + (A ⊓ Body.subgroup e.inner)
  suffices h : Real.log (Nat.card e.W) + D.vol ≤ R.vol + B.vol by
    change covol R + covol B ≤ covol D
    unfold covol
    linarith only [h]
  let g (p : e.W × e.W) := p.2 + e.passive p.1
  let f (p : e.W × e.W) := (p.1 - g p, g p)
  have hf : Function.LeftInverse (fun q => (q.1+q.2, q.2 - e.passive (q.1+q.2))) f :=
    fun p => by simp [f,g]
  unfold Body.vol
  rw [← logSize_univ,
    ← logSize_prod Set.univ_nonempty ⟨_, D.zero_mem⟩]
  refine (logSize_le_of_injOn f ?_ hf.injective.injOn).trans (logSize_prod_le ..)
  rintro ⟨x,y⟩ ⟨_,hy⟩
  obtain ⟨u,hu,v,⟨hv,hv'⟩,rfl⟩ := hy
  refine ⟨?_,u,hu,v + e.passive x,ha v x hv,(add_assoc ..).symm⟩
  change x - (u+v+e.passive x) ∈ e.base
  rw [add_comm (u+v), ← sub_sub]
  refine e.base.sub_mem (e.inner_base ?_)
    (e.base.add_mem (e.pref_base hu) (e.inner_base hv'))
  rw [Reel.inner, AddMonoidHom.mem_ker, map_sub, e.passive_passive, sub_self]

lemma reveal {A : Pack t.pad I} (active : t.Active A)
    {X : Sheet T t.paper I} {m a j b : ℕ} {z y : Pt T} {ρ : H}
    (hs : (t.upgrade b).Stamp X t.pref z m ρ)
    (hy : Near (z + a • (t.upgrade b).due X) y)
    (ha : (t.upgrade b).Admits X y ((t.upgrade b).payment ρ a) (t.vault A) j) :
    t.Reveals A := by
  intro δ hδ
  by_contra! hf
  have h : weight t.base + U.std δ ≤ X.level (blanket t.pref + t.vault A) := by
    rw [← d.cost_lin, ← X.level_blanket]
    change _ + sn (t.pad.rate * _) ≤ _
    rw [← X.value_plain, Sheet.level, ← map_add]
    refine X.value_mono (fun n i => le_trans (add_le_add le_rfl ?_) (restore _ _ (active n i)))
    have h := hf n i
    rw [Visible, not_le, ← lt_sub_iff_add_lt'] at h
    rw [covol, Body.vol, Body.coe_push]
    exact h.le
  have hp : 0 < U.std δ := by ultra with i; exact hδ
  exact (lt_add_of_pos_right (weight t.base) hp).not_ge (h.trans (hs.visibility hy ha))

lemma SmallScale.flat (s : SmallScale t) : t.fee 0 = Fee.flat t.base := by
  have e : t.reserve = t.base := by
    funext n
    rw [Tape.reserve, Tape.base, Reel.reserve, Reel.base, s.flush]
  unfold Tape.fee Fee.flat
  congr

namespace Program.Won
variable {X : Late T t.pad b} {p : Program t b} {z : Pt T} {m k : ℕ} {ρ : H}
variable (h : p.Won X z m ρ) (s : SmallScale t)
include h s

lemma stamp (hk : p.coreCost ≤ k+1) :
    (t.upgrade k).Stamp X.root t.pref z m ρ := by
  apply Fee.stamp s.modest _ h.proof
  · change (Fee.flat t.base).Admits _ _ _ _ _
    rw [← s.flat]
    exact h.issued.core.mono h.issued.root hk
  · change t.pref ⊔ t.inner = t.base
    rw [sup_comm]
    exact funext fun n => (t n).join_kernel

variable {J : Type} [Fintype J]
variable (mt : X.Matched) (f : Request b J)
include mt

lemma packet (hk : p.coreCost ≤ k+1) (hj : p.price J ≤ k+1) (a : ℕ) :
    let F := t.upgrade k
    let y := z + a • F.due X.root
    let σ := F.payment ρ a
    F.Funded (f.sheet X) y σ ∧ F.Admits (f.sheet X) y σ (t.vault (p.payload f)) 1 := by
  have fine := X.toRoot (X.orbit _ f.late)
  have st := (h.stamp s hk).finer fine
  have near := Near.add (Near.refl z) (((fine.due (t.upgrade k)).symm).smul a)
  have old := h.issued.funded_payload f
  constructor
  · apply st.funded _ near
    change (Fee.flat t.base).Funded _ _ _
    rwa [← s.flat]
  · apply st.admits _ (t.vault_inner _) near
    change (Fee.flat t.base).Admits _ _ _ _ _
    rw [← s.flat]
    exact (h.issued.payload f mt).mono old hj

lemma dispatch (hk : p.coreCost ≤ k+1) (hj : p.price J ≤ k+1)
    {A : Pack t.pad f.tag} (soft : Soft A) (act : t.Active A)
    {a j : ℕ} (ha : (t.upgrade k).Admits (f.sheet X) (z + a • (t.upgrade k).due X.root)
      ((t.upgrade k).payment ρ a) (t.vault A) j) :
    t.Reveals (p.payload f ⊓ A) := by
  have fine := X.toRoot (X.orbit _ f.late)
  obtain ⟨hz,hp⟩ := h.packet s mt f hk hj a
  apply reveal ((p.active_payload f).inf act) ((h.stamp s hk).finer fine)
    (.add .rfl ((fine.due _).symm.smul a)) (j := 1 + j)
  have hpa := hp.inf ha hz (t.soft_vault (p.soft_payload f)) (t.soft_vault soft)
  unfold Tape.vault at hpa
  rw [inf_inf_inf_comm, inf_idem] at hpa
  exact hpa

end Program.Won

theorem winVisibility : WinVisibility := by
  intro S d t b T X p s mt z m ρ h J _ f
  let k := max p.coreCost (p.price J)
  have hk : p.coreCost ≤ k+1 := (le_max_left ..).trans (Nat.le_succ k)
  have hj : p.price J ≤ k+1 := (le_max_right ..).trans (Nat.le_succ k)
  have fine := X.toRoot (X.orbit _ f.late)
  exact reveal (p.active_payload f) ((h.stamp s hk).finer fine)
    (.add .rfl ((fine.due _).symm.smul 0)) (h.packet s mt f hk hj 0).2

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
