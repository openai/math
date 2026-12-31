module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pontoon
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.DialReturns
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DockBlend
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Calendar docking and quote limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT Emission Podium
variable {κ : ℕ}

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
  {c : Calendar x b y} {F : Face} {m : S.Records} {n : T.Records} {p : ℝ}

omit [Serre.Available] in
lemma repeat_spare {A} (b : U.Branch V) (h : RoleSpare U A) : RoleSpare V (A ∘ b.base) := by
  obtain ⟨r, hr, ar⟩ := h
  exact ⟨r, hr, b.tendsto.eventually ar⟩

lemma DialAccord.kit (h : DialAccord κ c F m n p) : ∀ᶠ j in V.f, m.kit (b.base j) = n.kit j :=
  h.matched.tray.mono fun _ e => congrArg Tray.kit e.symm

@[instance_reducible]
def ramp (κ : ℕ) (c : Calendar x b y) (F : Face) (m : S.Records) (n : T.Records) :
    Dock (stand κ m U F) (stand κ n V F) b (x.lamp m) (y.lamp n) :=
  ⟨(c.dock m n F).good, (c.dock m n F).lens, (c.dock m n F).grade⟩

lemma DialAccord.safe (h : DialAccord κ c F m n p) : (ramp κ c F m n).Safe where
  good := h.matched.accepts
  oldLamp := .of_forall fun i => ⟨(h.oldLamp i).toGood, (h.oldLamp i).dark, (h.oldLamp i).unit⟩
  newLamp := .of_forall fun j => ⟨(h.newLamp j).toGood, (h.newLamp j).dark, (h.newLamp j).unit⟩
  face := rfl
  pad := le_rfl
  batch := le_rfl
  trim _ := repeat_spare b
  kit := h.kit.mono fun _ e => e.le
  scale {z A r} w := by
    refine ⟨(p/2)⁻¹, ?_⟩
    filter_upwards [(h.rate w).eventually (lt_mem_nhds (half_lt_self h.pos))] with j hj
    rw [le_inv_mul_iff₀ (half_pos h.pos)]
    exact (le_div_iff₀ ((stand κ n V F).unit_pos ..)).mp hj.le

variable {P Q : Plate (x.lamp m)} {P' Q' : Plate (y.lamp n)}

lemma Shore.ofRows (r : (c.dock m n F).Rows P P') : Shore c F m n P P' :=
  r.mono fun _ hi ok A v f a => (hi ok A v f a).tints

lemma Shore.top : Shore c F m n ⊤ ⊤ :=
  .of_forall fun _ _ _ _ _ _ => (RangePair.top _).tints

lemma Shore.bot : Shore c F m n ⊥ ⊥ :=
  .of_forall fun _ _ _ _ _ _ => (RangePair.bot _).tints

lemma Shore.sup (r : Shore c F m n P P') (s : Shore c F m n Q Q') :
    Shore c F m n (P ⊔ Q) (P' ⊔ Q') :=
  (r.and s).mono fun i hi ok A v f a => (hi.1 ok A v f a).sup (hi.2 ok A v f a)
    ((c.dock m n F).lens i ok).scales.exact

lemma Shore.inf (r : Shore c F m n P P') (s : Shore c F m n Q Q') :
    Shore c F m n (P ⊓ Q) (P' ⊓ Q') :=
  (r.and s).mono fun i hi ok A v f a => (hi.1 ok A v f a).infOp (hi.2 ok A v f a)
    ((c.dock m n F).lens i ok).scales.exact

namespace DialAccord

variable {z : Qty} (h : DialAccord κ c F m n p)
include h

lemma limit (r : Shore c F m n P P') (s : Shore c F m n Q Q') {l : ℝ}
    (fee : ∀ A e, OrdMark (stand κ n V F) z A e →
      Tendsto (plateQuote (stand κ n V F) P' Q' A e) V.f (𝓝 l))
    (A e) (w : OrdMark (stand κ m U F) z A e) :
    Tendsto (plateQuote (stand κ m U F) P Q A e) U.f (𝓝 (l / p)) := by
  let cost (j : J) (A : Tokens) :=
    (y.lamp n j).ν ((P'.cut j A).defect (Q'.cut j A))
  refine Dock.divided (t := stand κ n V F) (b := b)
    (new := fun j => cost j (A (b.base j))) ?_ ?_
  · filter_upwards [h.safe.good, h.safe.oldLamp, b.eventually_iff.mp h.safe.newLamp, r, s,
      w.allowed.valid, w.allowed.fits, w.plain] with i hi old new ri si v f a
    apply (Lamp.νLimit ((c.dock m n F).lens i hi) old new
      ((ri hi _ v f a).defectLimit (si hi _ v f a) ((c.dock m n F).lens i hi).scales)).congr'
    filter_upwards [b.back i] with j ji
    rw [ji]
    rfl
  · apply ((fee _ _ (h.safe.mark w)).div (h.rate w) h.pos.ne').congr
    intro j
    exact div_div_div_cancel_right₀ ((stand κ n V F).unit_pos ..).ne' _ _

lemma le (r : Shore c F m n P P') (s : Shore c F m n Q Q')
    (fee : OrdLE (stand κ n V F) z P' Q') : OrdLE (stand κ m U F) z P Q := by
  intro A e w
  have u := h.limit r s (l := 0) fee A e w
  rw [zero_div] at u
  exact u

end DialAccord

variable
  {a : ℚ} {t : Narrow x} {u : Narrow y} {d : ℕ}

lemma Plashes.coats (r : Plashes c F t u m n) (a z k) :
    (c.dock m n F).Coats ((t.duo F a m).cut z k) ((u.duo F a n).cut z k) :=
  r.mono fun _ hi ok => hi ok z k

lemma Twinkles.shore (r : Twinkles c F t u m n) (a z k) :
    Shore c F m n ((t.duo F a m).cut z k) ((u.duo F a n).cut z k) :=
  .ofRows ((r.version a).cut z k)

omit [Serre.Available] in
lemma dry {M : Machine I} {l : Lamps M} (hl : ∀ i, (l i).Balanced) (P : Plate l) :
    P.push l.τ = ⊥ := by
  funext i A
  change ((l i).τ.app _).push _ = ⊥
  rw [(hl i).dark]
  simp

namespace DialAccord

variable (h : DialAccord κ c F m n p) (r : Twinkles c F t u m n)
  (v : Pledge (stand κ n V F) κ (u.punch n) d a (u.duo F a n))

include h r

lemma quotes (q : Quotes (stand κ n V F) a (u.duo F a n)) :
    Quotes (stand κ m U F) a (t.duo F a m) := by
  intro x
  obtain ⟨g, cg, hg⟩ := q x
  exact ⟨fun z => g z / p, cg.div_const _, fun z w =>
    h.limit (r.shore a z false) (r.shore a z true) (hg z w)⟩

include v

lemma rates : (t.duo F a m).Rates (stand κ m U F) (head F a) where
  white := v.rates.white
  zone := v.rates.zone
  low w := h.le (r.shore a _ true) (r.shore a _ false) (v.rates.low w)
  anti w w' e k := h.le (r.shore a ..) (r.shore a ..) (v.rates.anti w w' e k)
  kill w := by
    have k := v.rates.kill w
    rw [dry h.newLamp] at k
    rw [dry h.oldLamp]
    exact h.le .bot (r.shore a _ true) k
  bounded {x z} w A g f := by
    obtain ⟨l, -, hl⟩ := h.quotes r v.quotes x
    exact ⟨l z + 1, (hl z w A g f).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma sales (s : DialSurface κ t U F a m) (c' : Plashes c F t u m n) :
    (t.duo F a m).Sales (stand κ m U F) (head F a) := by
  intro x z w k
  have v := v.sales x z w k
  exact {
    raises := v.raises
    free := s.free
    blend l b := h.safe.blend h.old.full h.new.full (s.free l b) (v.free l b)
        ((r.version a).cut ..) (c'.coats a z k) ((r.version a).cut ..) (v.blend l b) }

end DialAccord
end OAI.NumberTheory.Langlands.LatticeModifications.XP
