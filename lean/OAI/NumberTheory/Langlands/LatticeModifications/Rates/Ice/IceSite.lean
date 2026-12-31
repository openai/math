module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice.IceBill
public import OAI.NumberTheory.Langlands.LatticeModifications.DriftApart
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.PostBox
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Icing: local bills from sample layers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice

open CategoryTheory.Langlands

open FieldSetup Scope Quake MGL EN Real Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

/-- Site of a customer at the given offset, allowing changed but
reduction-compatible string. -/
structure Holds (P : SeedPatch q s) (g : Offset S.n F) (x : q.Site s) : Prop where
  mem : g ∈ P.mask
  label : x.label = P.root.addr g
  matchAt : x.MatchAt (P.mark g) 1

def Layers (U : Set l.J) (r mesh : ℝ) (L : ℕ) (P : SeedPatch q s) : Prop :=
  ∀ {I : Type} (A : Set I) (y : I → q.Site s) (g : I → Offset S.n F),
    (∀ i ∈ A, Holds P (g i) (y i)) → ∃ Z : Fin L → Set I,
      (∀ k, Z k ⊆ A) ∧
      (∀ i ∈ A, ∃ k, ∃ j ∈ Z k, (g j)⁻¹ * g i ∈ S.chart.cube mesh) ∧
      ∀ k, (Z k).Pairwise fun i j => Shield U r (y i) (y j)

variable {τ I : Type}


structure Grounds (U : Set l.J) (r mesh : ℝ) (L : ℕ)
    (J : Set (AutoSpace S.n F)) (m : Micro) (M : Bool) (P : τ → SeedPatch q s) : Prop where
  label (i g) : g ∈ (P i).mask → (P i).root.addr g ∈ J
  layers (i) : Layers U r mesh L (P i)
  far {i j g h x y} : Holds (P i) g x → Holds (P j) h y →
    ¬(j = i ∧ h⁻¹ * g ∈ S.chart.cube m.coldSide) → Far U r M x y

variable {U : Set l.J} {J : Set (AutoSpace S.n F)}
  {m : Micro} {M : Bool} {P : τ → SeedPatch q s} {L : ℕ}

private lemma Grounds.nets {r mesh t d} (G : Grounds U r mesh L J m M P)
    {y : I → q.Site s} {g : I → Offset S.n F} {slot : I → τ}
    (h : ∀ i, Holds (P (slot i)) (g i) (y i))
    (hc : ∀ i j, slot i = slot j → (g j)⁻¹ * g i ∈ S.chart.cube mesh →
      Hook t d mesh (y i) (y j))
    (a : I) :
    ∃ Z : Option (τ × Fin L) → Set I, Nets M U r t d mesh y a
      (fun i => slot a = slot i ∧ (g a)⁻¹ * g i ∈ S.chart.cube m.coldSide) Z := by
  let X (w : τ) := { i | slot i = w ∧
    ¬(slot a = slot i ∧ (g a)⁻¹ * g i ∈ S.chart.cube m.coldSide) }
  choose Z hZ hcover hsep using fun w =>
    G.layers w (X w) y g (fun i hi => hi.1 ▸ h i)
  refine ⟨fun i => i.elim ∅ (fun wk => Z wk.1 wk.2), ?_, ?_, fun i hi => ?_⟩
  · rintro (_|⟨w,k⟩)
    · exact Set.pairwise_empty _
    · exact hsep ..
  · rintro (_|⟨w,k⟩) i hi
    · exact False.elim hi
    · exact G.far (h i) (h a) (hZ w k hi).2
  · obtain ⟨k,j,hj,he⟩ := hcover (slot i) i ⟨rfl,hi⟩
    exact ⟨some (_,k), j,hj,hc i j (hZ _ k hj).1.symm he⟩

lemma Holds.offset {X : SeedPatch q s} {g h} {x y}
    (hx : Holds X g x) (hy : Holds X h y) :
    x.label = (y.offset (h⁻¹ * g)).label := by
  unfold Site.offset
  rw [hx.label, hy.label]
  simp [Loupe.addr, mul_smul]

/-- Short-time budget. -/
structure Duration (S : FieldSetup F) (t : S.clock.Color) (depth d : ℝ) : Prop where
  pos : 0 < depth
  time : 0 < d
  span (i) : d * exp 1 * S.clock.speed (S.dial t none).color i ≤ depth

variable [HaveKinematics]

private lemma hook {X : SeedPatch q s} {g h} {x y} {depth mesh t d}
    (hx : Holds X g x) (hy : Holds X h y)
    (hd : Duration S t depth d)
    (ht : Ordered p q.shape s t)
    (hxy : Tags.String.Box (Fr.ideal p) (fun _ => depth) x.string y.string)
    (hc : h⁻¹ * g ∈ S.chart.cube mesh) :
    Hook t d mesh x y := by
  intro b j hj
  refine ⟨_,hc,Site.see_box hxy hd.pos (hx.offset hy)
    (l.kinematics.sorted (subset_closure ht) _) hd.time (fun i => ?_) b⟩
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hj.le) hd.time.le)
    (S.clock.speed_pos _ _).le) (hd.span _)

def Warm (l : S.Scope p) (s : Bool) (n : ℕ) (J : Set (AutoSpace S.n F))
    (m : Micro) (t : S.clock.Color) : Prop :=
  ∀ {q : l.Quake}, Ordered p q.shape s t → ∀ x : q.Site s,
    x.string.Bounded n → x.label ∈ J → ∀ j, (x.songs t m j).Clear

variable [GenericKit.{0}] {K : LabelKit} {A : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox A p C}
variable [HaveLocale]

lemma Grounds.cold [Fintype τ]
    {f : Fleet A p} {big η b colors loss depth u d H : ℝ}
    {t : S.clock.Color} {x : Chip} {n : ℕ} {k : Fin m.trunc} {v}
    (G : Grounds U (big * m.rowScale true) (4 * (b * m.rowScale true)) L J m M P)
    (hw : Warm l s n J m t)
    (hs : SnowBank l f.tuner n U q.shape s t big η J m)
    (hr : SnowRings S f.tuner b η m)
    (hweek : f.RawWeek S.chassis m)
    (ht : Ordered p q.shape s t)
    (hb : ∀ i, ((P i).root.center.string s).Bounded n)
    (hcling : ∀ i, (P i).Clings u v depth)
    (hslots : (Fintype.card τ : ℝ) * L + 1 ≤ colors)
    (hmath : IceMath m colors x loss H u d)
    (he : loss = Coal.amount S.clock k.val x colors * η)
    (htime : Duration S t depth d)
    (hd : f.has D) (hc : f.Consistent D) (hair : D.OnAir S.chassis x m) :
    D.Cold x m (m.coldBank k M) P t u v H := by
  classical
  intro I _ hI Y slot g hu a
  let y := fun i => (Y i).site s
  have box (i) : Tags.String.Box (Fr.ideal p) (fun _ => depth)
      ((P (slot i)).root.center.string s) (y i).string :=
    hcling _ _ (hu i).2.2
  have ho (i) : Holds (P (slot i)) (g i) (y i) := by
    refine ⟨(hu i).1,(hu i).2.1,?_⟩
    rw [Site.MatchAt, Site.window_one]
    exact ⟨(hu i).2.1, (SameReduction.via_box_iff).mpr ⟨_,htime.pos,(box i).symm⟩⟩
  have contact (i j) (h : slot i = slot j)
      (hg : (g j)⁻¹ * g i ∈ S.chart.cube (4 * (b * m.rowScale true))) :
      Hook t d (4 * (b * m.rowScale true)) (y i) (y j) := by
    refine hook (ho i) (h.symm ▸ ho j) htime ht ((box i).symm.trans ?_) hg
    rw [h]; exact box _
  obtain ⟨Z,hz⟩ := G.nets ho contact a
  have htier (i) : (y i).string.Bounded n :=
    ((box i).bounded_iff (.const (by exact_mod_cast p.prop.one_lt.le) htime.pos)).mp (hb _)
  have hl (i) : (y i).label ∈ J := (ho i).label ▸ G.label _ _ (ho i).mem
  apply deliver (y := y) (t := t) k M x
  have pr := price (k := k) hmath hs hr hweek hd hc hair hI htier hl
    (fun i => hw ht _ (htier i) (hl i)) hz (by simpa using hslots) he
  let inside (i : I) := slot a = slot i ∧ (g a)⁻¹ * g i ∈ S.chart.cube m.coldSide
  have e : (fun i => if slot a = slot i ∧ (g a)⁻¹ * g i ∈ S.chart.cube m.coldSide then 0 else H) =
      (fun i => @ite ℝ (inside i) (Classical.propDecidable _) 0 H) := by
    funext i
    dsimp only [inside]; split_ifs <;> rfl
  rw [e]
  exact pr

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ice
