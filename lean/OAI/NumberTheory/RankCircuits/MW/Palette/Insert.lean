/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Tree

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Rotor _root_.OAI.NumberTheory.RankCircuits.MW.Palette.Tree Basin Assembly

variable {P} {c : ℝˢ} {F : S.V.Flag} {J : ι → ℝ}

theorem Anchor.base (h : P.Anchor c F J) (cap : R.Cap c) :
    Fuel P c F ∧ Capped (cost P Finset.univ F) (P.bill J) := by
  have x : Capped (S.height F) 0 :=
    h.cheap.down (through (S.height_le h.box (by trop only [cap.2,R.below])))
  refine ⟨⟨h.box,by trop only [x,S.height_nn F],fun i b =>
    by trop only [h.pulse i b,R.pulse_nn (P.x i) b F]⟩, ?_⟩
  rw [cost,bill,Finset.mul_sum,← zero_add (∑ _ : ι, (_ : ℝ))]
  exact x.add (Capped.sum _ (fun i _ =>
    (h.pulse i false).mul (y_price P i) (P.mark_seed i).le.1))

theorem pass_positive (P : Palette R ι) :
    pass P Finset.univ (fun _ => true) = P.mark := rfl

theorem mkInsert (cap : R.Cap c) (h : P.Anchor c F J) {g : Scale}
    (lo : S.r ≤ g) (hi : g < S.k.f)
    {k : ℝ} (l : Tree.floor P c Finset.univ F (up k)) :
    P.Insert c F g (2^Fintype.card ι * (P.bill J - k) + k) := by
  obtain ⟨f,b⟩ := h.base cap
  obtain ⟨Y,f',l',p,v⟩ := run cap f l
  rw [lands,pass_positive] at l'
  rw [Finset.card_univ] at p v
  obtain ⟨Z,z,t,d⟩ := S.recover_near f'.box cap.1 (by trop only [cap.2,R.below])
    (by trop -triggers only [f'.cheap]) (v:=C.G.res g.v) (by rtrop) (by rtrop)
  refine ⟨Z,z,?_,?_,?_⟩
  · have k' : Capped (cost P Finset.univ F - up k) (P.bill J - k) := by
      rw [Capped,EmbedStd.sub]; trop -triggers only [b]
    exact (((k'.mul ((HasSt.ofNat 2).pow _) (by positivity)).down p).add
      (.refl k)).down (by rw [sub_add_cancel]; exact through t)
  · have n : Fog R Z Y := by rw [Fog,Flag.d₁_comm]; rtrop only [d,lo,hi]
    have s := (n.trans l').sd cap z (Flag.Within.move _ h.box)
    rw [S.sd,carry] at s
    trop -triggers only [s]
  · intro j o
    have q : Z.leak j Z ≤ Y.d₁ Z + 2^Fintype.card ι * F.leak j F := by
      cash only [Z.leak_triangle j Z Y Y,v j o] unfold [Flag.d₁]
    have u := div_le_div_of_nonneg_right q S.dim_pos.le
    rw [add_div,mul_div_assoc] at u
    trop -triggers only [u,d]

theorem insert_rough (cap : R.Cap c) (h : P.Anchor c F J) {g : Scale}
    (lo : S.r ≤ g) (hi : g < S.k.f) :
    P.Insert c F g (2^Fintype.card ι * P.bill J) := by
  simpa using mkInsert cap h lo hi (k:=0) (fun G _ _ _ => by
    rw [EmbedStd.zero]; exact .of_le (S.height_nn G))

def signed (ε : ι → Bool) : Mark ι :=
  fun i => if ε i then unit i else -unit i

theorem signed_valid (C : Cabinet) (ε : ι → Bool) : Permits C (signed ε) := by
  intro i; unfold signed; split
  · exact Admits.unit i
  · exact (Admits.unit i).neg

theorem signed_mass (ε : ι → Bool) (i) : mass (signed ε i) = 1 := by
  unfold signed; split <;> simp [mass,unit,Pi.single_apply]

theorem gate_signed (P : Palette R ι) (ε : ι → Bool) :
    P.gate (signed ε) = pass P Finset.univ ε :=
  Finset.prod_congr rfl fun i _ => by
    unfold signed out; split
    · rw [P.ink_unit]
    · rw [map_neg,P.ink_unit]

theorem insert_sharp {B : Basin R} (X : B.Pt) (p : P.Anchor B.c X.flag J)
    {g : Scale} (lo : S.r ≤ g) (hi : g < S.k.f)
    (lower : ∀ ε h, P.spot (signed ε) X h → P.bill J ≤ B.rate*h) :
    P.Insert B.c X.flag g (P.bill J) := by
  suffices Tree.floor P B.c Finset.univ X.flag (up (P.bill J)) by
    simpa using mkInsert B.cap p lo hi this
  intro Y ε f l
  obtain ⟨h,s⟩ := B.sell f.cheap
  rw [lands,←gate_signed] at l
  have d := l.sd B.cap f.box (Flag.Within.move _ X.box)
  exact ((HasSt.of_up _).le s).mp (lower ε h
    (arrive X f.box (by trop -triggers only [d]) (.st s)))
