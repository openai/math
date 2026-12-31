module

public import OAI.NumberTheory.Langlands.Slots
public import OAI.NumberTheory.Langlands.StorageTransport
import OAI.NumberTheory.Langlands.PackOn.Stitch
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Free generation of pack transports

A coherent pack comparison on colored slots is determined freely
by its values at one singleton per color.
Existence: the comparisons form a partial commutative monoid
graded by disjoint union of charts. Multiply out generating
comparisons at singletons; prove coherence, i.e., independence of
the chosen parenthesized assembly, via a lemma to pluck one slot
out of any assembly.
-/

namespace OAI.NumberTheory.Langlands
open scoped Ac
open Slots

namespace PackOn

section

variable {S T : Store} {B : ChartBook S} {C : ChartBook T} {ρ : S.Hom T}
  {M : Ac} [Tensor M] (L : PackOn C M) (p : B.Morphism C ρ)

public theorem sendsE : C.Sends 1 C.empty (p B.empty) := by
  rw [ChartBook.Sends, C.sends_one, p.loc, C.loc_empty, B.loc_empty, ρ.bot]

public theorem ren_congr' {i j m n}
    (h : C.Sends m i j) (h' : C.Sends n i j) (e : m = n) :
    (L.ren h).hom = (L.ren h').hom := by cases e; rfl

@[expose] public def before : PackOn B M where
  bat i := L.bat (p i)
  unit := L.unit.trans (L.ren (sendsE p))
  join h := L.join (p.split h)
  ren h := L.ren (p.sends h)
  ren_one i := (L.ren_congr' _ (C.sends_one _) ρ.one).trans (L.ren_one _)
  ren_seq h h' := (L.ren_seq ..).trans (L.ren_congr' _ _ (ρ.mul ..).symm)
  ren_agree _ _ e := L.ren_agree _ _ (by rw [p.loc]; exact ρ.agree e)
  join_ren h hi hj hk := L.join_ren (p.split h) ..
  join_assoc _ _ _ _ := L.join_assoc ..
  join_braid h := L.join_braid (p.split h)
  join_unit_left i := by
    have e := L.join_ren (C.split_left (p i)) (sendsE p) (C.sends_one _) (C.sends_one _)
    rw [L.ren_one, Mor.seq_aid] at e
    rw [IsoA.trans_hom, raₐ% wr_seq, ← e, L.join_unit_left]
  join_unit_right i := by
    have e := L.join_ren (C.split_right (p i)) (C.sends_one _) (sendsE p) (C.sends_one _)
    rw [L.ren_one, Mor.seq_aid] at e
    rw [IsoA.trans_hom, raₐ% wl_seq, ← e, L.join_unit_right]

end

section

variable {κ : Type*}
variable {M : Ac} [Tensor M] {K L : PackOn (book κ) M}
variable (c : ∀ a, K.Needle L (single (a, 0)))

private inductive Sew : {i : (book κ).Chart} → K.Needle L i → Prop
  | empty : Sew (hook K L)
  | atom (a) {i m} (h : (book κ).Sends m (single (a, 0)) i) : Sew (turn h (c a))
  | pair {i j k x y} (h : (book κ).Split i j k) (hx : Sew x) (hy : Sew y) : Sew (stitch h x y)

private theorem locOne (s : Slot κ) :
    (book κ).loc (single s) = ({s} : Set (Slot κ)) := Finset.coe_singleton _

private theorem uniloc : Function.Injective (book κ).loc := Finset.coe_injective

private theorem inductionBook {p : (book κ).Chart → Prop} (e : p (book κ).empty)
    (step : ∀ (s : Slot κ) i j, (book κ).Split (single s) i j → p i → p j) :
    ∀ i, p i := by
  classical
  intro (i : Finset (Slot κ))
  induction i using Finset.induction_on with
  | empty => exact e
  | @insert s i hs ih =>
      refine step s i _ ?_ ih
      change (store κ).Split ((book κ).loc (single s)) (↑i : Set (Slot κ))
        (↑(insert s i) : Set (Slot κ))
      rw [locOne, Finset.coe_insert]
      exact ⟨Set.disjoint_singleton_left.mpr hs, Set.singleton_union⟩

private theorem sendsOne {m : Move κ} {s i} (h : (book κ).Sends m (single s) i) :
    (book κ).loc i = ({m s} : Set (Slot κ)) := by
  rw [← h, locOne]
  exact Set.image_singleton

private theorem route (s : Slot κ) : ∃ m, (book κ).Sends m (single (s.1, 0)) (single s) := by
  classical
  let m := Move.swap (x := (s.1, 0)) (y := s) rfl
  refine ⟨m, ?_⟩
  rw [ChartBook.Sends, locOne, locOne]
  change m '' _ = _
  rw [Set.image_singleton]
  exact congrArg (fun v => ({v} : Set (Slot κ))) (Equiv.swap_apply_left ..)

private theorem sew_exists : ∀ i, ∃ x : K.Needle L i, Sew c x :=
  inductionBook ⟨_, .empty⟩ fun s i j h ih => by
    obtain ⟨x,hx⟩ := ih
    obtain ⟨m,hm⟩ := route s
    exact ⟨_, .pair h (.atom _ hm) hx⟩

variable {c}

private theorem sew_empty' {i} {x : K.Needle L i} (hx : Sew c x) :
    ∀ e : i = (book κ).empty, e ▸ x = hook K L := by
  induction hx with
  | empty => intro; rfl
  | atom a h =>
      rintro rfl
      have hs := sendsOne h
      rw [(book κ).loc_empty] at hs
      exact False.elim (Set.singleton_ne_empty _ hs.symm)
  | pair h _ _ ih jh =>
      rintro rfl
      obtain rfl := uniloc ((h.left_le.trans_eq (book κ).loc_empty).antisymm bot_le
        |>.trans (book κ).loc_empty.symm)
      obtain rfl := uniloc ((h.right_le.trans_eq (book κ).loc_empty).antisymm bot_le
        |>.trans (book κ).loc_empty.symm)
      exact (congrArg₂ (stitch h) (ih rfl) (jh rfl)).trans (stitch_hook _)

private def Plucked {s i} (u : K.Needle L (single s)) (x : K.Needle L i) : Prop :=
  ∀ {j} (h : (book κ).Split (single s) j i), ∃ y, Sew c y ∧ stitch h u y = x

private theorem pluck_pair {s i j k} {u : K.Needle L (single s)}
    {x : K.Needle L i} {y : K.Needle L j}
    (h : (book κ).Split i j k) (px : Plucked (c := c) u x) (hy : Sew c y)
    (hi : s ∈ (book κ).loc i) :
    Plucked (c := c) u (stitch h x y) := by
  have hle : (book κ).loc (single s) ≤ (book κ).loc i := by
    rw [locOne]
    exact Set.singleton_subset_iff.mpr hi
  obtain ⟨a,ha⟩ := (book κ).exists_prefix hle
  obtain ⟨w,hw,rfl⟩ := px ha.symm
  intro b hb
  obtain ⟨h₁,h₂⟩ := ha.symm.split_assoc h
  have h' : (book κ).Split a j b :=
    ⟨h₁.disjoint, h₂.symm.eq_diff.trans hb.symm.eq_diff.symm⟩
  exact ⟨_, Sew.pair h' hw hy, (stitch_assoc _ _ _ _ ..).symm⟩

private theorem pluck (s : Slot κ) {m : Move κ}
    (hm : (book κ).Sends m (single (s.1, 0)) (single s))
    {i} {x : K.Needle L i} (hx : Sew c x) :
    Plucked (c := c) (turn hm (c _)) x := by
  have hs : s ∈ (book κ).loc (single s) := by rw [locOne]; exact rfl
  induction hx with
  | empty =>
      intro j h
      have : s ∈ (book κ).loc (book κ).empty := h.left_le hs
      rw [(book κ).loc_empty] at this
      exact False.elim this
  | @atom a i n hn =>
      intro j h
      change Move κ at n
      have hs' : s ∈ (book κ).loc i := h.left_le hs
      rw [sendsOne hn] at hs'
      have e : n (a, 0) = s := (Set.mem_singleton_iff.mp hs').symm
      obtain rfl : i = single s := uniloc (by rw [sendsOne hn, e, locOne])
      obtain rfl : j = (book κ).empty :=
        uniloc (by rw [h.symm.eq_diff, sdiff_self, (book κ).loc_empty])
      obtain rfl : a = s.1 := (n.color (a, 0)).symm.trans (congrArg Prod.fst e)
      refine ⟨_, .empty, (hook_stitch _).trans (turn_agree _ _ _ ((agree_iff ..).mpr ?_))⟩
      rw [locOne]
      rintro _ rfl
      rw [sendsOne hm] at hs
      exact (Set.mem_singleton_iff.mp hs).symm.trans e.symm
  | @pair i j k _ _ h hx hy ih jh =>
      intro a ha
      have : s ∈ (book κ).loc k := ha.left_le hs
      rw [← h.union] at this
      rcases this with hi | hj
      · exact pluck_pair h ih hy hi ha
      · rw [stitch_comm]
        exact pluck_pair h.symm jh hx hj ha

private theorem sew_uniq : ∀ i {x y : K.Needle L i}, Sew c x → Sew c y → x = y :=
  inductionBook
    (fun hx hy => (sew_empty' hx rfl).trans (sew_empty' hy rfl).symm)
    fun s i j h ih x y hx hy => by
      obtain ⟨m,hm⟩ := route s
      obtain ⟨_,hx',rfl⟩ := pluck s hm hx h
      obtain ⟨_,hy',rfl⟩ := pluck s hm hy h
      rw [ih hx' hy']

private theorem sew_turn {m i} {x : K.Needle L i} (hx : Sew c x) :
    ∀ {j} (h : (book κ).Sends m i j), Sew c (turn h x) := by
  induction hx with
  | empty =>
      intro j h
      obtain rfl := uniloc (h.symm.trans ((book κ).sends_empty m))
      rw [turn_hook]; exact .empty
  | atom a h =>
      intros
      rw [turn_seq]; exact .atom ..
  | @pair i j _ _ _ h _ _ ih jh =>
      intro _ hk
      obtain ⟨_,hi⟩ := (book κ).exists_sends m i
      obtain ⟨_,hj⟩ := (book κ).exists_sends m j
      rw [turn_stitch hi hj hk]
      exact .pair _ (ih hi) (jh hj)

end

variable {κ : Type*} {T : Store} {C : ChartBook T} {ρ : (store κ).Hom T}
  {M N : Ac} [Tensor M] [Tensor N]
  {K : PackOn (book κ) N} {L : PackOn C M}
  {p : (book κ).Morphism C ρ} {F : TFun N M}

private abbrev tip (r : K.Transport L p F) (i) :
    (L.before p).Needle (K.after F) i := r.bat i

private theorem tip_stitch (r : K.Transport L p F) {i j k}
    (h : (book κ).Split i j k) :
    stitch h (tip r i) (tip r j) = tip r k := by
  refine IsoA.ext (((L.before p).join h).hom_isIso.cancel_left.mp ?_)
  rw [stitch_hom]
  exact (r.join h).symm

private theorem tip_eq (r : K.Transport L p F)
    (c : ∀ a, (L.before p).Needle (K.after F) (single (a, 0)))
    (hc : ∀ a, c a = r.bat _)
    {i x} (hx : Sew c x) : x = tip r i := by
  induction hx with
  | empty => exact (eq_hook (tip_stitch ..)).symm
  | atom a h =>
      refine IsoA.ext (((L.before p).ren h).hom_isIso.cancel_left.mp ?_)
      rw [turn_hom, hc]
      exact (r.ren h).symm
  | pair _ _ _ ih jh => rw [ih, jh, tip_stitch]

/-- Coherent transport over slots is determined on singleton slots. -/
public theorem Transport.slot_ext {r s : K.Transport L p F}
    (h : ∀ a, r.bat (single (a, 0)) = s.bat (single (a, 0))) : r = s := by
  have e : r.bat = s.bat := funext fun i => by
    obtain ⟨_,hx⟩ := sew_exists (fun a => tip r (single (a, 0))) i
    exact (tip_eq r _ (fun _ => rfl) hx).symm.trans (tip_eq s _ h hx)
  cases r; cases s; congr

variable (K L p F)

/-- Arbitrary assignment at singleton slots extends to a coherent transport. -/
public theorem warp
    (c : ∀ a, IsoA (L.bat (p (single (a, 0)))) (F (K.bat (single (a, 0))))) :
    ∃ r : K.Transport L p F, ∀ a, r.bat (single (a, 0)) = c a := by
  change ∀ a, (L.before p).Needle (K.after F) (single (a, 0)) at c
  choose x hx using sew_exists c
  refine ⟨⟨x, ?_, ?_⟩, ?_⟩
  · intro i j k h
    rw [sew_uniq k (hx k) (.pair h (hx i) (hx j))]
    exact stitch_hom h (x i) (x j)
  · intro m i j h
    rw [sew_uniq j (hx j) (sew_turn (hx i) h)]
    exact turn_hom h (x i)
  · intro a
    apply sew_uniq _ (hx _)
    exact turn_one (c a) ▸ (Sew.atom a ((book κ).sends_one _))

end PackOn
end OAI.NumberTheory.Langlands
