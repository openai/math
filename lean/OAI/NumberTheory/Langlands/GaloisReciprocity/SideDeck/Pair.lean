module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensMove
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Switch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests

/-!
# Pairs of specialized cuts

Camera arithmetic, P8 §72. `Ready` collects our standing hypotheses on
a side deck. `pair` a specialization intersection in the arithmetic of
this side. Recall that in a `Setting` we look at a twin pair of slots, at
joint broad width, specializing to a duration sufficiently tall to
capture the whole lens (pair of top cuts).

For two settings of the same shot and slots the interval of all cuts
below the lens is isomorphic preserving rank and marked pairs. To compare
comparable widths, use a shuttle (radix isomorphism) on the aperture of
the common slot containing both given slots. To compare durations, use
the prefix embedding; all pairs in the larger duration lie inside the
prefix, since the rank of the lens is constant from the tower law for
elengths and raw contact.
-/

@[expose] public section

noncomputable section

/-! ## Pairs in a single setting -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k b F s}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

/-- Camera background assumptions (passes through installation). -/
structure Ready (D : SideDeck k b F s) : Prop where
  law : k.Laws
  mount : b.Valid
  slot : F.SlotLaw
  deck : D.Good
  pane : k.PaneLaw
  marg {X : Shape K} {A : Alphabet} (x : (F.slot X).Cut A) :
    k.Marginal (b.r.tile A) (s.form X.thick) (D.read x)

/-- Pair intersection. -/
def pair (D : SideDeck k b F s) (d : Shot) (w t : ℝ)
    (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    k.Acut (b.r.tile A) w d.p (-t) 0 :=
  D.sp d.p w t x ⊓ D.sp d.p w t y

theorem pair_flip (D : SideDeck k b F s) (d : Shot) (w t)
    (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    D.pair d.flip w t y x = D.pair d w t x y := inf_comm ..

theorem rise (s : Side) (m : U.Starts X) :
    (s.form U.thick).toFun ≤ᵐ[K.κ] (s.form X.thick) :=
  (s.form_ae_le ..).mpr m

theorem grow (m : U.Starts X) (hw : (s.form X.thick).mass < w) :
    (s.form U.thick).mass < w :=
  (mass_le (rise s m)).trans_lt hw

namespace Ready

variable (r : D.Ready)
include r

theorem hallAt {p} (hp : p ∈ k.m.retained)
    {G : Profile K.G} (hw : G.mass ≤ w) :
    k.Hall p w G :=
  ⟨r.law, r.pane, hp, hw⟩

section
variable {p : Nat.Primes} (hp : p ∈ k.m.retained)
  (hw : (s.form X.thick).mass < w)

include hw in
theorem sp_top :
    D.sp p w t (⊤ : (F.slot X).Cut A) =
      k.aper (b.r.tile A) w p (-t) 0 (s.form X.thick) := by
  rw [sp, r.deck.read_top hw]
  rfl

include hw in
theorem sp_into (m : U.Starts X) (x : (F.slot U).Cut A) :
    D.sp p w t (F.into m x) = D.sp p w t x := by
  rw [sp, sp, r.deck.read_into m hw]

include hp in
theorem sp_mono : Monotone (D.sp p w t (X := X) (A := A)) :=
  fun _ _ le => (r.law.station hp).sp_mono _ _ _ _ (r.deck.read_mono le w)

include hp hw

theorem zone_sp (x : (F.slot X).Cut A) :
    k.Zoned (b.r.tile A) w p (-t) 0 (s.form X.thick) (D.sp p w t x) :=
  SetUp.zoned_sp_read r.deck (r.hallAt hp hw.le) hw x

theorem sp_le (x : (F.slot X).Cut A) :
    D.sp p w t x ≤ k.aper (b.r.tile A) w p (-t) 0 (s.form X.thick) :=
  (r.sp_mono hp le_top).trans_eq (r.sp_top hw)

end

section
variable (h : d.Setting k s X Y w t)
include h

theorem hp : d.p ∈ k.m.retained := h.retained r.law

theorem hall : k.Hall d.p w (s.form X.thick) :=
  r.hallAt (r.hp h) h.broad_left.le

theorem pair_mono {x x' : (F.slot X).Cut A} {y y' : (F.slot Y).Cut A}
    (lx : x ≤ x') (ly : y ≤ y') :
    D.pair d w t x y ≤ D.pair d w t x' y' :=
  inf_le_inf (r.sp_mono (r.hp h) lx) (r.sp_mono (r.hp h) ly)

theorem pair_top :
    D.pair d w t (⊤ : (F.slot X).Cut A) (⊤ : (F.slot Y).Cut A) =
      k.lens (b.r.tile A) w d.p (-t) 0 (s.form X.thick) (s.form Y.thick) := by
  rw [pair, r.sp_top h.broad_left, r.sp_top h.broad_right]
  rfl

theorem pair_le (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    D.pair d w t x y ≤ k.aper (b.r.tile A) w d.p (-t) 0 (s.form X.thick) :=
  inf_le_left.trans (r.sp_le (r.hp h) h.broad_left x)

theorem zone_pair (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    k.Zoned (b.r.tile A) w d.p (-t) 0 (s.form X.thick) (D.pair d w t x y) := by
  have hy := r.zone_sp (t := t) (r.hp h) h.broad_right y
  have hx := r.zone_sp (t := t) (r.hp h) h.broad_left x
  have H := r.hallAt (r.hp h) (fitsPair h.broad.le)
  let G := s.form X.thick ⊔ s.form Y.thick
  have l : (s.form X.thick).toFun ≤ᵐ[K.κ] G :=
    Eventually.of_forall fun _ => le_sup_left
  have l' : (s.form Y.thick).toFun ≤ᵐ[K.κ] G :=
    Eventually.of_forall fun _ => le_sup_right
  apply (H.zoneMono l (r.pair_le h x y)).mp
  apply H.inf
  · exact (H.zoneMono l (r.sp_le (r.hp h) h.broad_left x)).mpr hx
  · exact (H.zoneMono l' (r.sp_le (r.hp h) h.broad_right y)).mpr hy

theorem zone_pair_right (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    k.Zoned (b.r.tile A) w d.p (-t) 0 (s.form Y.thick) (D.pair d w t x y) := by
  rw [← pair_flip]
  exact r.zone_pair h.flip y x

end
end Ready
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

/-! ## Equivalence of pairs in different settings -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k b F s}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

abbrev Still (D : SideDeck k b F s) (d : Shot) (X Y : Shape K) (w t : ℝ) (A : Alphabet) :=
  ↥(Set.Iic (D.pair d w t (⊤ : (F.slot X).Cut A) (⊤ : (F.slot Y).Cut A)))

namespace Ready

variable {w' t' w'' t'' : ℝ}
variable (r : D.Ready) (h : d.Setting k s X Y w t) (h' : d.Setting k s X Y w' t')
include r h

def tag (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) : D.Still d X Y w t A :=
  ⟨D.pair d w t x y, r.pair_mono h le_top le_top⟩

/-- Equivalence preserving ranks and marked pairs. -/
def Transfer (r : D.Ready) (h : d.Setting k s X Y w t)
    (h' : d.Setting k s X Y w' t') (A : Alphabet) : Prop :=
  ∃ e : D.Still d X Y w t A ≃o D.Still d X Y w' t' A,
    (∀ z, rk (e z).1 = rk z.1) ∧ (∀ x y, e (r.tag h x y) = r.tag h' x y)

namespace Transfer

variable {r h h'} {h'' : d.Setting k s X Y w'' t''}

theorem symm (l : r.Transfer h h' A) : r.Transfer h' h A := by
  obtain ⟨e,k,j⟩ := l
  refine ⟨e.symm, fun z => ?_, fun x y => ?_⟩
  · simpa using (k (e.symm z)).symm
  · rw [← j, OrderIso.symm_apply_apply]

theorem trans (l : r.Transfer h h' A) (m : r.Transfer h' h'' A) :
    r.Transfer h h'' A := by
  obtain ⟨e,k,j⟩ := l
  obtain ⟨e',k',j'⟩ := m
  exact ⟨e.trans e', fun z => (k' (e z)).trans (k z),
    fun x y => (congrArg e' (j x y)).trans (j' x y)⟩

end Transfer

theorem transferFast {l u}
    (f : Ferry.Fast l u (D.pair d w t (⊤ : (F.slot X).Cut A) (⊤ : (F.slot Y).Cut A)))
    (eq : ∀ (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A),
      l (D.pair d w t x y) = D.pair d w' t' x y) :
    r.Transfer h h' A := by
  let e : D.Still d X Y w t A ≃o D.Still d X Y w' t' A := {
    toFun z := ⟨l z, (f.mono z.2).trans_eq (eq _ _)⟩
    invFun z := ⟨_ ⊓ u z, Set.mem_Iic.mpr inf_le_left⟩
    left_inv z := Subtype.ext (f.back z.2)
    right_inv z := Subtype.ext (f.onto ((show z.1 ≤ _ from z.2).trans_eq (eq _ _).symm))
    map_rel_iff' {x y} := f.le_iff x.2 y.2
  }
  exact ⟨e, fun z => f.rank_eq z.2, fun x y => Subtype.ext (eq x y)⟩

omit h in
theorem readSlot (hw : (s.form X.thick).mass < w) (x : (F.slot X).Cut A) :
    D.read x w ≤ k.slot (b.r.tile A) w (s.form X.thick) :=
  (r.deck.read_mono le_top w).trans_eq (r.deck.read_top hw)

theorem transferTime (le : t ≤ t') :
    r.Transfer h (h.enlarge le_rfl le) A := by
  refine r.transferFast _ _ (k.fast_slide _ _ _ (neg_le_neg le) _ _) (fun x y => ?_)
  exact h.slide_sp_pair r.law _ le (r.readSlot h.broad_left x) (r.readSlot h.broad_right y)

theorem transferWide (le : w ≤ w') :
    r.Transfer h (h.enlarge le le_rfl) A := by
  let G := s.form X.thick ⊔ s.form Y.thick
  let h₂ := h.enlarge le le_rfl
  obtain ⟨q,hq,u⟩ := (r.law.frequently_retained.and_eventually
    (r.law.cof_shuttle (b.r.tile A) (r.hp h) G)).exists
  have sh := u hq (fitsPair h.broad.le) le
  let C := b.r.tile A
  let L := k.radWin C q w w' d.p (-t) 0
  let B := k.aper C w' d.p (-t) 0 G
  have aux {Z : Shape K} (g : (s.form Z.thick).toFun ≤ᵐ[K.κ] G)
      (hw : (s.form Z.thick).mass < w) (z : (F.slot Z).Cut A) :
      D.sp d.p w' t z ≤ B ∧ L (D.sp d.p w' t z) = D.sp d.p w t z := by
    refine ⟨?_, (sh.mono g).sp_read _ _ (r.deck.normal z).read hw⟩
    exact (r.sp_le (r.hp h) (hw.trans_le le) z).trans ((r.hall h₂).aper_mono _ _ _ g)
  have X' := aux (Z := X) (Eventually.of_forall fun _ => le_sup_left) h.broad_left
  have Y' := aux (Z := Y) (Eventually.of_forall fun _ => le_sup_right) h.broad_right
  apply Transfer.symm
  have f := sh.fast (-t) 0
  apply r.transferFast _ _ (f.smaller (inf_le_left.trans (X' ⊤).1))
  intro x y
  exact (f.inf (X' x).1 (Y' y).1).trans (congrArg₂ (· ⊓ ·) (X' x).2 (Y' y).2)

theorem transferLarger (hw : w ≤ w') (ht : t ≤ t') :
    r.Transfer h (h.enlarge hw ht) A :=
  (r.transferWide h hw).trans (r.transferTime _ ht)

theorem transfer (A) : r.Transfer h h' A :=
  (r.transferLarger h (le_max_left w w') (le_max_left t t')).trans
    (r.transferLarger h' (le_max_right w w') (le_max_right t t')).symm

include h' in
theorem pairWeight (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    rk (D.pair d w t x y) = rk (D.pair d w' t' x y) := by
  obtain ⟨e, rk', tag'⟩ := r.transfer h h' A
  have eq := rk' (r.tag h x y)
  rw [tag'] at eq
  exact eq.symm

end Ready
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
