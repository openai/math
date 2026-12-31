module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesVertical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Locally

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open Limits

variable {k : Type} [CommRing k] {D E : Display k} {X Y : D.Test}

section family
variable {ι : Type*} {U : ι → D.Test}

/-- A covering family of tests. -/
def Covering (f : ∀ i, U i ⟶ X) : Prop := Sieve.ofArrows U f ∈ D.J X

namespace Covering
variable {f : ∀ i, U i ⟶ X}

theorem sieve (hf : Covering f) {S : Sieve X} (h : ∀ i, S (f i)) : S ∈ D.J X := by
  refine D.J.superset_covering ?_ hf
  intro Z a ha
  obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists ha
  exact S.downward_closed (h i) g

theorem trans (hf : Covering f) {S : Sieve X} (h : ∀ i, S.pullback (f i) ∈ D.J (U i)) :
    S ∈ D.J X := by
  refine D.J.transitive hf _ (fun Z a ha => ?_)
  obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists ha
  rw [Sieve.pullback_comp]
  exact D.J.pullback_stable g (h i)

theorem comp (hf : Covering f) {κ : ι → Type*} {V : ∀ i, κ i → D.Test}
    {g : ∀ i j, V i j ⟶ U i} (hg : ∀ i, Covering (g i)) :
    Covering (fun t : Sigma κ => g t.1 t.2 ≫ f t.1) := by
  apply hf.trans
  intro i
  apply (hg i).sieve
  intro j
  rw [Sieve.pullback_apply]
  exact Sieve.ofArrows_mk _ (fun t : Sigma κ => g t.1 t.2 ≫ f t.1) ⟨i, j⟩

theorem id (X : D.Test) : Covering (fun _ : Unit => 𝟙 X) := by
  refine D.J.superset_covering ?_ (D.J.top_mem X)
  intro Z a _
  exact (Sieve.mem_ofArrows_iff ..).mpr ⟨(), a, (Category.comp_id _).symm⟩

theorem baseChange (hf : Covering f) {g : Y ⟶ X} {P : ι → D.Test}
    {p : ∀ i, P i ⟶ Y} {q : ∀ i, P i ⟶ U i} (h : ∀ i, IsPullback (p i) (q i) g (f i)) :
    Covering p := by
  rw [Covering, Sieve.ofArrows_eq_pullback_of_isPullback f h]
  exact D.J.pullback_stable g hf

variable {P : ∀ ⦃Z⦄, (Z ⟶ X) → Prop}

theorem locally (hf : Covering f) (h : ∀ i ⦃Z⦄ (g : Z ⟶ U i), P (g ≫ f i)) :
    Locally X P := hf.sieve h

theorem locally_trans (hf : Covering f)
    (h : ∀ i, Locally (U i) (fun _ g => P (g ≫ f i))) : Locally X P := by
  apply hf.trans
  intro i
  apply D.J.superset_covering _ (h i)
  intro Z a ha W b
  rw [← Category.assoc]
  exact ha b

end Covering
end family

/-- A finite vertical flat covering family. -/
structure VCover (X : D.Test) where
  ι : Type
  [finite : Finite ι]
  Y : ι → D.Test
  f : ∀ i, Y i ⟶ X
  vflat : ∀ i, VFlat (f i)
  covering : Covering f

attribute [instance] VCover.finite

namespace VCover
variable (c : VCover X)

def id (X : D.Test) : VCover X where
  ι := Unit
  Y _ := X
  f _ := 𝟙 X
  vflat _ := .id _
  covering := .id _

def bind (d : ∀ i, VCover (c.Y i)) : VCover X where
  ι := Σ i, (d i).ι
  Y t := (d t.1).Y t.2
  f t := (d t.1).f t.2 ≫ c.f t.1
  vflat t := ((d _).vflat _).comp (c.vflat t.1)
  covering := c.covering.comp (fun i => (d i).covering)

variable [IsSite D] (g : Y ⟶ X)

theorem hasPullback (i : c.ι) : HasPullback g (c.f i) :=
  (c.vflat i).hasPullback g

attribute [local instance] hasPullback

noncomputable def pull : VCover Y where
  ι := c.ι
  Y i := pullback g (c.f i)
  f i := pullback.fst g (c.f i)
  vflat i := (c.vflat i).baseChange (.of_hasPullback ..)
  covering := c.covering.baseChange (fun i => .of_hasPullback g (c.f i))

noncomputable def snd (i : c.ι) : (c.pull g).Y i ⟶ c.Y i :=
  pullback.snd g (c.f i)

theorem square (i : c.ι) :
    IsPullback ((c.pull g).f i) (c.snd g i) g (c.f i) :=
  .of_hasPullback g (c.f i)

end VCover

namespace BasicCover
variable (c : BasicCover X)

theorem vflat (i : c.ι) : VFlat (c.f i) := ⟨c.cartesian i, c.basic.flat i⟩

theorem covering : Covering c.f :=
  Precoverage.generate_mem_toGrothendieck (J := D.basic) ⟨c, rfl⟩

def vcover : VCover X where
  ι := c.ι
  Y := c.Y
  f := c.f
  vflat := c.vflat
  covering := c.covering

section
variable [IsSite D] (g : Y ⟶ X)

noncomputable def pull : BasicCover Y where
  ι := c.ι
  Y := (c.vcover.pull g).Y
  f := (c.vcover.pull g).f
  cartesian i := ((c.vcover.pull g).vflat i).cartesian
  basic := c.basic.baseChange (fun i => (c.vflat i).base_square (c.vcover.square g i))

noncomputable def snd (i : c.ι) : (c.pull g).Y i ⟶ c.Y i :=
  c.vcover.snd g i

theorem square (i : c.ι) :
    IsPullback ((c.pull g).f i) (c.snd g i) g (c.f i) :=
  c.vcover.square g i

end

def map (F : DisplayMap D E) [IsSiteMap F] : BasicCover (F.obj X) where
  ι := c.ι
  Y i := F.obj (c.Y i)
  f i := F.map (c.f i)
  cartesian i := ((c.vflat i).map F).cartesian
  basic := by
    simp only [F.base_map]
    exact c.basic

def empty (X : D.Test) [Subsingleton X.base.unop] : BasicCover X where
  ι := Empty
  Y := Empty.elim
  f i := i.elim
  cartesian i := i.elim
  basic := .inl ⟨Empty.elim, Subsingleton.elim .., fun i => i.elim⟩

def ofPositiveFree (f : Y ⟶ X) (hc : Cartesian f)
    (hf : PositiveFree (baseMap f)) : BasicCover X where
  ι := Unit
  Y _ := Y
  f _ := f
  cartesian _ := hc
  basic := .inr ⟨⟨inferInstance, inferInstance⟩, fun _ => hf⟩

variable [IsSite D] (X) {ι : Type} [Finite ι] {U : ι → Aff k} {p : ∀ i, U i ⟶ X.base}

noncomputable def lift (hp : AffBasic p) : BasicCover X where
  ι := ι
  Y i := (Lift.ofFlat X _ (hp.flat i)).test
  f i := (Lift.ofFlat X _ (hp.flat i)).f
  cartesian i := (Lift.ofFlat X _ (hp.flat i)).cartesian
  basic := by
    simp only [Lift.base]
    exact hp

@[simp] theorem base_lift (hp : AffBasic p) (i : ι) :
    baseMap ((lift X hp).f i) = p i := (Lift.ofFlat X _ (hp.flat i)).base

end BasicCover

theorem Locally.of_empty [Subsingleton X.base.unop] {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} :
    Locally X P :=
  (BasicCover.empty X).covering.locally (fun i => (show Empty from i).elim)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
