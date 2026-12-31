module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.MesaSlim
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Leap
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.GapTile
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Traverse
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeChanges

/-! # Fee for a smaller slice

Two moves:
* At actuals, gap tile using a receipt for both palettes.
* Across the middle, leap with the slim palette, earning the wider wage via entry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open Supply Emission XP Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Oriel DG _root_.CategoryTheory
set_option autoImplicit false

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {R : Roster} {S : Wall.Shape R} (j : S.Flare)
  {A : Ordnance S} (F₀ : Face) {F : Face} {d : Wall.Dial S F}
  (ν : A.D.Trace) (N : Set A.D.Stone)
  {I : Type} {T : Theme I} {x : Years K T} {U : UFrame I} {c : Seal.Mode}
  {m} (t : Narrow x) (b : x.Buttons) (s : ℕ → ℕ)
  (p : (A.alcove d).Bounty (x.venue U c F m))

structure SmallSlice : Prop where
  admits : (x.stage U).Admits c F₀ F m
  pays : ∃ k, p.Pays k
  fee : HemFee j ν N t b s 1 p (x.next U c F₀ m F m).obj

variable {j F₀ ν N t b s p}


theorem received_slice [DayLaw] [BookLaw] [SealLaw]
    [WhAPI] [BureauAPI] [TileAPI] [ReceptionAPI]
    (sub : F₀ ⊆ F) (slots : F₀.slots = F.slots)
    (admits : (x.stage U).Admits c F₀ F m)
    {a₀} (back : t.Backed U F₀ a₀ m b s)
    {u : Narrow x} (same : ∀ {y}, 0 ≤ y → Twin (m.station U F₀) (brow t m y) (brow u m y))
    {k a} (table : ∃ adm, Reception j k ν 1 N a b s adm p ∧ adm N u) :
    SmallSlice j F₀ ν N t b s p := by
  obtain ⟨_, tab, here⟩ := table
  have paid := tab.backed ⟨tab.coin, subset_rfl⟩ here
  have aug := Theme.Records.Augment.self (U := U) m sub slots
  have issue : (x.stage U).Admission c F₀ m F m 1 :=
    ⟨back.choose_spec.age.sale c paid.choose_spec.age aug, admits⟩
  refine ⟨admits, tab.pays, ?_⟩
  intro _ _ _ _ _ _ _ _ amb res bal e he st w ord y hy α
  have points := issue.points
  rw [(x.stage U).cast_eq _ issue.includes] at points
  have chg := tab.pays.choose_spec.income_isCharge st α issue.target.staffed
  have ov : Overlap U F₀ m m (brow t m y) (brow u m y) :=
    ⟨_, same hy, .of_forall fun _ _ _ _ _ => .refl _⟩
  have h := gap_tile aug admits tab.mode tab.mode issue.includes points
    ⟨_,_,_,hy,back,rfl⟩ ⟨_,_,_,hy,paid,rfl⟩ ov w chg 1
  rw [DMap.collect_one, inv_one, one_smul] at h
  exact h.trans (ReceptionAPI.trace amb res tab bal he st here ord hy α)

omit [Serre.Available] in
private lemma size (j : S.Flare) (r : ℝ) (y : ℚ) (z : ℂ) :
    r • (ribbon j 1 y * z) = ribbon j r y * z := by
  have e : ribbon j r y = r * ribbon j 1 y := by unfold ribbon; ring
  rw [e, Complex.real_smul, Complex.ofReal_mul, mul_assoc]

omit [Serre.Available] in
private lemma square {A B C D : DGCat.{0}} {f : A ⟶ B} {g : C ⟶ D} {ι : A ⟶ C} {κ : B ⟶ D}
    [Stable D] {z : D.Obj → ℂ} (chg : IsCharge (C := D.triCat) z) (r)
    (h : CommSq ι f g κ) :
    (g.collect r z) ∘ ι.obj = f.collect r (z ∘ κ.obj) := by
  change ι.pull (g.collect r z) = f.collect r (κ.pull z)
  rw [← DMap.collect_one, ← DMap.collect_one, ← chg.collect_comp,
    ← chg.collect_comp, one_mul, mul_one, h.w]

theorem fee_slice [Leap] [BareLaw]
    {J : Type} {T' : Theme J} {x' : Years K T'} {V : UFrame J}
    {β : U.Branch V} {f : Shift x β x'} {a n u b' r v}
    {q : (A.alcove d).Bounty (x'.venue V c F n)}
    (sub : F₀ ⊆ F) (slots : F₀.slots = F.slots)
    (shine : Shine f b b' s F₀ a t u m n r) (air : f.Air b b' s F m n r)
    (toll : r = v) (up : c.up)
    (meal : SmallSlice j F₀ ν N u b' s q)
    (carries : p.Carries q ((bareDepot K c).emit f F m n) r) {τ} (paid : p.Pays τ) :
    HemFee j ν N t b s v⁻¹ p (x.next U c F₀ m F m).obj := by
  intro _ _ _ _ _ _ _ _ amb res bal e he st w ord y hy α
  have law := bareLaw K c
  have left : (x.venue U c F m).Staffed :=
    ⟨inferInstanceAs (Finite ↥F), _, law.base.bench air.src⟩
  have right : (x'.venue V c F n).Staffed :=
    ⟨inferInstanceAs (Finite ↥F), _, law.base.bench air.tgt⟩
  have sq := law.air.enter shine.toAir air
    ⟨sub, slots, shine.src, air.src, (law.air.passport air).admits meal.admits⟩
    ⟨sub, slots, shine.tgt, air.tgt, meal.admits⟩
  obtain ⟨_, hp⟩ := meal.pays
  have chg := hp.income_isCharge st α right
  obtain ⟨_, ord', read⟩ := Leap.across shine up ord hy (chg.pull (x'.next V c F₀ n F n))
  rw [← toll, ← carries.income st α left right paid hp]
  refine (congrArg _ (square chg r sq)).trans ?_
  exact read.trans ((congrArg (r⁻¹ • ·) (meal.fee amb res bal he st ord' hy α)).trans (size ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
