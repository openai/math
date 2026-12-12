module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Bound
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Contact
import OAI.NumberTheory.Transcendence.Geo.Resolution.Order

/-!
# The companion problem

At a positive bound r, we create a new problem asking to
lower that bound. The companion tests both the original
ideal at the original marking and the residual ideal at r.
Using intrinsicness of order it is compatible with similarity.
Crucially it is simple, since the residual ideal already has
order at most r on the cosupport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F R S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}
  {T : Finset ℕ} {w : ℕ → ℕ}
  {r : ℕ+}

namespace Problem

def companion (p : Problem P m) (B : Border P) (w : ℕ → ℕ)
    (r : ℕ+) : Problem P (m*r) where
  H := p.H
  I := p.H ⊔ (p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ))
  le := le_sup_left

lemma accept_companion (h : Neat p.H) (hc : Neat C) :
    (p.companion B w r).Accept C ↔
      p.Accept C ∧ p.residual B w ≤ fil p.H C r := by
  constructor
  · intro a
    have le : p.H ≤ C := a.le
    have flag : Flag p.H C := ⟨h,hc,le⟩
    have e : p.I ^ (r:ℕ) ⊔ p.residual B w ^ (m:ℕ) ≤ fil p.H C ((m:ℕ)*r) :=
      le_sup_right.trans a.order
    refine ⟨⟨le,(flag.pow_le_iff r.pos).mp ?_⟩,
      (flag.pow_le_iff m.pos).mp (le_sup_right.trans e)⟩
    rw [mul_comm]
    exact le_sup_left.trans e
  · rintro ⟨a,j⟩
    refine ⟨a.le,sup_le le_fil (sup_le ?_ (power_le_fil j m))⟩
    rw [PNat.mul_coe, Nat.mul_comm]
    exact power_le_fil a.order r

namespace Bound

variable (h : p.Bound B F c w r)
include h

lemma simple_companion : (p.companion B w r).Simple := by
  refine simple_iff.mpr fun a => ⟨a.order, fun lt => ?_⟩
  obtain ⟨hit,j⟩ := (accept_companion h.neat P.neat_m).mp a
  have g : Grade p.H P.m r (p.residual B w) := ⟨j,h.low hit⟩
  exact (g.pow (hit.flag h.neat P.neat_m) m).not_le
    (le_sup_right.trans (le_sup_right.trans lt))

lemma turn_of_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.turn s).Bound B' F c (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  exact h.turn x a j

lemma turn_companion (x : Cross B B' s S)
    (a : (p.companion B w r).Accept s.C) :
    (p.companion B w r).turn s =
      (p.turn s).companion B' (reweight w B.n S m r) r := by
  obtain ⟨a,j⟩ := (accept_companion h.neat s.neat).mp a
  have carries : s.Carries p.H ((m:ℕ)*r)
      (p.companion B w r).I
      ((p.turn s).I ^ (r:ℕ) ⊔ (p.turn s).residual B' (reweight w B.n S m r) ^ (m:ℕ)) := by
    rw [h.residual_turn x a j (h.weight_add a x.center)]
    have := (s.carries_ctrl a.order).pow r
    rw [Nat.mul_comm] at this
    exact (this.sup ((s.carries_ctrl j).pow m)).change Same.add_left (by rfl)
  exact Problem.ext rfl (carries.ctrl_eq h.neat a.le)

lemma companion_iff {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) (hc : B.Center S C) :
    (p.companion B w r).Accept C ↔ (q.companion B w r).Accept C := by
  rw [accept_companion h.neat hc.neat, accept_companion h'.neat hc.neat,
    ← sim.accept hc]
  apply and_congr_right
  intro a
  rw [h.residual_order hc a.le,
    h'.residual_order hc ((sim.accept hc).mp a).le,
    sim.order_iff h.fit h'.fit hc a]

lemma similar_companion {q : Problem P m} (h' : q.Bound B F c w r)
    (sim : Similar B p q) :
    Similar B (p.companion B w r) (q.companion B w r) := by
  refine Similar.coinduct (fun {P} B p' q' => ∃ (p q : Problem P m) (w : ℕ → ℕ),
    p' = p.companion B w r ∧ q' = q.companion B w r ∧
    p.Bound B F c w r ∧ q.Bound B F c w r ∧ Similar B p q)
    ⟨_,_,_,rfl,rfl,h,h',sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩
    exact fun _ _ => h.companion_iff h' sim
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl,h,h',sim⟩ _ _ s _ x a
    have b := (h.companion_iff h' sim x.center).mp a
    exact ⟨_,_,_,h.turn_companion x a,h'.turn_companion x b,
      h.turn_of_companion x a,h'.turn_of_companion x b,
      sim.turn x ((accept_companion h.neat s.neat).mp a).1⟩

lemma pure_companion {W : Ideal P.A} (hp : p.Pure W)
    (hb : B.Bare) (hit : (p.companion B w r).Hit) :
    (p.companion B w r).Pure W := by
  obtain ⟨a,j⟩ := (accept_companion h.neat P.neat_m).mp hit
  have g : Grade p.H P.m r p.I := by
    rw [← residual_eq (w := w) hb.mon_top]
    exact ⟨j,h.low a⟩
  have ne : p.H ≠ W := by
    intro eq
    apply g.not_le_left
    rw [eq]
    exact hp.accept.sub
  have e : r = m := Subtype.ext (g.unique (hp.grade h.neat ne a P.neat_m P.proper))
  subst r
  have acc := (accept_companion (B := B) (w := w) (r := m) h.neat hp.neat).mpr
    ⟨hp.accept, by rw [residual_eq hb.mon_top]; exact hp.eq.le⟩
  refine ⟨hp.neat, hp.le, le_antisymm acc.order (sup_le (p.companion B w m).le ?_)⟩
  rw [PNat.mul_coe, pow_mul]
  exact (Ideal.pow_right_mono (pow_le_fil.trans hp.eq.ge) m).trans
    (le_sup_left.trans le_sup_right)

lemma permit_of_companion (hr : gentle → 2 ≤ (r:ℕ))
    (hc : Neat C) (ok : (p.companion B w r).Permitted B False C) :
    p.Permitted B gentle C := by
  obtain ⟨a,j⟩ := (accept_companion h.neat hc).mp ok.accept
  refine ⟨a, fun hb ne W hp =>
    ok.shield hb ne W (h.pure_companion hp hb (ok.accept.hit ne)),
    fun ne => ⟨a.hit ne, fun hg => ?_⟩⟩
  exact (le_residual.trans j).trans ((fil_anti (hr hg)).trans
    (fil_mono le_sup_left (le_m ne)))

lemma lower {a : ℕ} (ha : a+1 = (r:ℕ))
    (done : ¬ (p.companion B w r).Bad B False) :
    p.Bound B F c w a :=
  { h with
    low := fun hit g => done
      ⟨(accept_companion h.neat P.neat_m).mpr ⟨hit,by rwa [ha] at g⟩, False.elim⟩ }

end Bound

end Problem

end OAI.NumberTheory.Transcendence.Resolution
