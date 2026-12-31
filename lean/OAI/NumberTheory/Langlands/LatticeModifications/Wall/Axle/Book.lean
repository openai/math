module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Fare

/-!
# Ledger descent goal and deduction of the Axle laws
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}

open Filter

class PivotLaw (S : Shape R) : Prop where
  eventually {D : Setting R} (a : Axle D S) (X : Screen D S) (L : ℕ) :
    ∀ᶠ m in atTop, Pivots a X L m

def Seen {a : Axle D S} (b : a.Float) (T : Trait S) (L : ℕ) : Prop :=
  ∃ (F : FieldOver R.toGround) (C : Scene S F) (g : Tariff D C),
    ∃ s t N, Watches b T L s t N g

class BookLaw (S : Shape R) : Prop where
  produce {D : Setting R} {a : Axle D S} {b : a.Float} :
    a.Good → b.Ready →
    ∀ᶠ m in atTop, Abundant S m →
      ∀ (Z : Screen D S), Z.level = m → Z.Valid →
        ∀ L, SetUp a Z L →
          ∀ T, Seen b T L → ∃ h, Ledger (Z := Z) b L T h

section
variable [ShadeLaw S] [PivotLaw S] [BookLaw S]
variable {a : Axle D S} {b : a.Float}

lemma book (good : a.Good) (ready : b.Ready) (L : ℕ)
    {X : Screen D S} (ex : X.Exhibits a.b a.U) :
    ∃ l, ∀ Z : Screen D S, X ≤ Z → Z.Valid → l ≤ Z.level →
      NeZero Z.level ∧ L ≤ Z.level ∧ Abundant S Z.level ∧
      ∀ T, Seen b T L → ∃ h, Ledger (Z := Z) b L T h := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp <| (BookLaw.produce good ready).and <|
    (ShadeLaw.often (S := S)).and <| (PivotLaw.eventually a X L).and (eventually_gt_atTop L)
  refine ⟨l, fun Z le v h => ?_⟩
  obtain ⟨p,q,r,u⟩ := hl _ h
  exact ⟨⟨by omega⟩,u.le,q,p q Z rfl v L ⟨u.le,X,le,ex,r⟩⟩

variable [CabinLaw S] [FlightLaw S] [RadioLaw S]

theorem float_ok : FloatLaw S where
  turn {F C} o {s} _ := by
    obtain ⟨L,stiff⟩ := RadioLaw.sharp o s
    refine ⟨L,-2 * ((R.p:ℝ)^L * -s),?_⟩
    intro D a b good ready t f w T N e hc hd X _ ex
    obtain ⟨l,hl⟩ := book good ready L ex
    refine ⟨l, fun Z le v hz => ?_⟩
    obtain ⟨inst,high,ab,p⟩ := hl Z le v hz
    have watch := w.watches stiff hc hd
    obtain ⟨h,ok⟩ := p T ⟨_,_,_,_,_,_,watch⟩
    exact ⟨h,ok.floats watch high ab⟩

theorem axle_ok : AxleLaw S where
  board := board
  turn {D a} good viable {X} _ ex := by
    let N₀ := Precision.exactOnly S
    obtain ⟨L,stiff⟩ := RadioLaw.coast a.b good.pos
    obtain ⟨l,hl⟩ := book good a.fixed_ready L ex
    refine ⟨l, fun Z le v hz T => ?_⟩
    obtain ⟨inst,high,ab,p⟩ := hl Z le v hz
    have seen : Seen a.fixed T L := by
      obtain ⟨_,_,_,_,w⟩ := viable
      exact ⟨_,_,_,_,_,_,w.watches good (stiff _ _) w.self T N₀⟩
    obtain ⟨h,ok⟩ := p T seen
    refine ⟨h, ok.verdant, ok.nonneg, ok.support, ok.dry, ?_, ?_, ?_⟩
    · intro A x hx d z gate wet zero draw
      exact ok.wet A x hx d (Z.t.app x) z gate wet zero rfl draw
    · intro F t s f w N
      exact (ok.floats (w.watches good (stiff _ _) w.self T N) high ab).nudge
    · intro F t s f w C g comp
      exact (ok.floats (w.watches good (stiff _ _) comp T N₀) high ab).pays

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
