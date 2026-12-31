module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Theorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Voyage.Joins.Mist
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Basket.Mix
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Board

/-!
# Movement payload through Dawn

Suppose given baskets on search stages. At a search result with a
trail, obtain basket. Enhanced with a delivery rule for mail:
solar rays having debit cleared through the stages flow exactly
in the search result (one-sided inclusion). Indeed, the negative calls
on inner rows disappear in search trace.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

namespace Steam

open Dawn Voyage

variable {V : Type} {n : V → ℝ} {Ω Ξ : Type}
  {L : Panel.Law (Ω × Ξ)}

section
variable {D : Deck n (Ω × Ξ)} {h : D.ladder.Good L}
  (u : Interior D h)

theorem valid (h : D.ladder.Good L) : ((h.loose .base).step 0).Valid L :=
  (h.loose_nonpos .base (by simp)).tower.valid 0

variable [EN.Env] [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime] {v : V} {δ : ℝ}

def nest [Win.RoomAPI] (b : Basket D.ladder D.X v p δ) :
    Basket (h.loose .base) u.Y v p δ where
  cab := b.cab
  cell := (b.cell.aboard h .base).pull (valid h) u.strict u.monic

variable {G : Type} {q : Slate G (Probe Ω (p := p))} {s : Shot q.q}
  (F : CellFlow (D.ladder.step 0) v D.X q s)

def glide : CellFlow ((h.loose .base).step 0) v u.Y q s :=
  down (valid h) u.strict u.monic (boardFlow h .base F)

theorem glides [Win.RoomAPI] {b : Basket D.ladder D.X v p δ}
    (hf : b.cell.Mail b.cab.bank q s F) :
    (nest u b).cell.Mail (nest u b).cab.bank q s (glide u F) :=
  (hf.aboard h .base).down (valid h) u.strict u.monic

omit [EN.Env] [Finite Ω] [Nonempty Ω] in
theorem glider {ys : s.B → D.hall v} {y : D.hall v} (hc : Clears F ys y) :
    debit (glide u F) (fun b => (u.hall v).cut _ _ ((u.dim v).restrict (ys b)))
        ((u.hall v).cut _ _ ((u.dim v).restrict y)) ≤
      q.v / q.w * s.B.avg (fun b => gap 0 ((u.dim v).restrict (ys b))) := by
  refine Clears.down (e := (h.loose .base).clock 0) (Q := D.hall v) (Z := u.hall v)
    (a := ys) (b := y) (F := boardFlow h .base F) (valid h) u.strict u.monic (u.dim v) ?_ (hc.aboard h .base)
  intro w z
  rw [Interior.dim, AR.Strict.dimmer, Win.dimmer_emb]

end

variable {R : AR n} {e : R.Stationary} {B : R.Rooms e} {x : R.C}
  {f : PosReal → Stage B x (Ω × Ξ)} {A : Cartridge B x (Ω × Ξ)}
  (t : Trail f L A)
  {v : V}

def tint (w : PosReal) (y : B v x) :=
  deck t.trace v w fun i => ((t.sub i).hall v).cut _ _ (t.follow v y i)

theorem lift_tint (w : PosReal) (y : B v x) :
    (A.hall v).lift (tint t w y) = (A.resonance v).R w y := by
  rw [t.cap]
  refine (t.trace.base_clock.btLimit_lift (fun i => (t.sub i).hall v)
    (A.hall v) w.property _).symm.trans (congrArg _ ?_)
  funext i
  rw [BT.lid, sup_inf_assoc_of_le _ (le_shift _ w.property.le)]
  rw [Win.Room.lift_cut, shift_zero, sup_comm]

variable [EN.Env] [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime] {δ : ℝ}

def Solar (y : B v x) : Prop :=
  ∃ g, Score.Bounded g ∧ 0 ≤ g ∧ y = (B v x).prism.send g

variable (bs : ∀ i, Basket (f i).ladder (f i).X v p δ)

def Delivered (b : Basket A.ladder A.X v p δ) : Prop :=
  ∀ {G : Type} {q : Slate G (Probe Ω (p := p))} {s : Shot q.q}
    (Fs : ∀ i, CellFlow ((f i).ladder.step 0) v (f i).X q s),
    (∀ i, (bs i).cell.Mail (bs i).cab.bank q s (Fs i)) →
      b.Carries q s fun F =>
        ∀ (ys : s.B → B v x) (y : B v x), (∀ j, Solar (ys j)) →
          (∀ i, Clears (Fs i) (fun j => (f i).T v (ys j)) ((f i).T v y)) →
            F.map (fun j => leftRaw (A.ladder.step 0) v A.X (tint t q.w (ys j))) ≤
              leftRaw (A.ladder.step 0) v A.X (tint t q.v y)

theorem delivered [Win.RoomAPI] [CabinetAPI] : ∃ b, Delivered t bs b := by
  let := t.ci
  obtain ⟨b, hb⟩ := Basket.mix t.trace (fun i => nest (t.sub i) (bs _))
  refine ⟨b, ?_⟩
  intro G q s Fs hf
  obtain ⟨F, hm, hj⟩ := hb (fun i => glide (t.sub i) (Fs _)) (fun i => glides _ _ (hf _))
  refine ⟨F, hm, ?_⟩
  intro ys y hsun hc
  refine hj.dry _ _ (fun i j => gap 0 (t.follow v (ys j) i))
    (fun i _ => glider (t.sub i) _ (hc _)) ?_
  intro j
  obtain ⟨g, hg, h0, he⟩ := hsun j
  rw [he]
  exact t.dry v hg h0

end Steam
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
