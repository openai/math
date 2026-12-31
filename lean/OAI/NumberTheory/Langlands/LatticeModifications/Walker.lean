module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pyre
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service

/-!
# Paid walk
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP
open DG Lab _root_.CategoryTheory

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {A B C : Scene L} {T : Type*} [Preorder T]

/-- Fly, reversible at equal tempo. -/
structure Wing (c : Seal.Mode) (p : Route ι κ) (X : Gadget A M) (Y : Gadget B M)
    (t u : T) (f : (A.sec c).C ⟶ (B.sec c).C) : Prop where
  le : t ≤ u
  fly : Fly c p X Y f 1
  back : u ≤ t → ∃ _ : IsIso f, Fly c p Y X (inv f) 1

variable {c : Seal.Mode} {p : Route ι κ}
  {X : Gadget A M} {Y : Gadget B M} {Z : Gadget C M} {t u v : T}
  {f : (A.sec c).C ⟶ (B.sec c).C}
  {g : (B.sec c).C ⟶ (C.sec c).C}

lemma Wing.id (h : Valid c p X) : Wing c p X X t t (𝟙 _) :=
  ⟨le_rfl,.nil h,fun _ => ⟨inferInstance, by rw [IsIso.inv_id]; exact .nil h⟩⟩

lemma Wing.trans (a : Wing c p X Y t u f) (b : Wing c p Y Z u v g) :
    Wing c p X Z t v (f ≫ g) where
  le := a.le.trans b.le
  fly := by simpa only [one_mul] using a.fly.trans b.fly
  back h := by
    obtain ⟨i,x⟩ := a.back (b.le.trans h)
    obtain ⟨j,y⟩ := b.back (h.trans a.le)
    refine ⟨inferInstance, ?_⟩
    rw [IsIso.inv_comp]
    simpa only [one_mul] using y.trans x

lemma Wing.symm (a : Wing c p X Y t u f) [IsIso f] (h : u ≤ t) :
    Wing c p Y X u t (inv f) where
  le := h
  fly := (a.back h).choose_spec
  back _ := ⟨inferInstance, by rw [IsIso.inv_inv]; exact a.fly⟩

end OAI.NumberTheory.Langlands.LatticeModifications.BP

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open _root_.CategoryTheory DG PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T} {b : U.Branch V}
  {β : TempoBand U} {p : x.Buttons} {s : ℕ → ℕ} {A : S.Patch}
  {g F : Face} {a : ℚ} {t : Narrow x}
  {m n : S.Records} {d e : Deck U} {w v : Face}

open Travel

namespace Oath

variable (o : Oath β p s A g F a t)
  (h : x.Ground β p s A g F)
  (c z : Seal.Mode)

local notation "R" => Theme.Farm.zone (A.sector U g F) β
local notation "D" => bareDepot K c
local notation "G(" m ")" => t.gadget U g a m z

omit [Serre.Available] in
lemma active (s₀ : (R).Station d w m) : (R).Active d w g where
  pal := ⟨le_rfl,s₀.pal.1.trans s₀.pal.2⟩
  le := s₀.pal.1
  covers k hk := by
    obtain ⟨r,pr,_,e⟩ := s₀.small _ hk
    rw [← e]
    exact pr.1

include h

omit [Serre.Available] in
lemma stand (s₀ : (R).Station d w m) : Stand β p s A g F d m := by
  have over := (h.era.under s₀.toLayout).mono s₀.pal.2
  exact ⟨over,(active s₀).covers,s₀.works,
    h.age over s₀.works h.ne (active s₀).covers⟩

variable [BoostLaw] [BareLaw]

include o

lemma wing_incl (k : (R).Inc d w m e v n)
    {r b : Tempo U} (le : r ≤ b)
    (cof : b ≤ r → ∃ i ∈ d, ∀ j ∈ e, j.tempo ≤ i.tempo) :
    BP.Wing c (railPath g) G(m) G(n) r b ((D).incl U x g m n) := by
  have d₁ := stand h k.src
  have d₂ := stand h k.tgt
  have inc := (h.proud D).incl k (active k.src) (active k.tgt)
  have B : Boost U p s g a t m n 1 :=
    ⟨inc,o.backed d₁,o.backed d₂,o.aligns d₁ d₂ k.deck k.agree inc⟩
  refine ⟨le, BoostLaw.forth c z B, fun t₀ => ?_⟩
  have i := (bareLaw K c).base.incl_iso inc d₁.age d₂.age k.deck (cof t₀)
  exact ⟨i, by simpa only [inv_one] using
    BoostLaw.back c z B d₁.age d₂.age k.deck (cof t₀)⟩

variable {i j : S.Pad U}

local notation "T₀" => Tram.see (Cabin.tram (Depot.fleet D U x)) (fun _ => g)

lemma wing_tile (k : (R).Tile i j n) :
    BP.Wing c (railPath g) G(i.data) G(j.data) i.tempo j.tempo
      ((T₀).direct i j n) := by
  have e : (T₀).enter i.face j.face j.data = 𝟙 _ :=
    (bareLaw K c).base.enter_id (h.grown k.tgt)
  have l := o.wing_incl h c z k.inc₁ k.step.1 (by
    intro b
    refine ⟨i.card, ?_, ?_⟩
    · simp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact le_rfl
    exact b)
  have r := o.wing_incl h c z k.inc₂ (le_refl j.tempo) (by
    intro _
    refine ⟨j.card, ?_, ?_⟩
    · simp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact k.step.1
    exact le_rfl)
  have ii := (r.back le_rfl).choose
  have iso : IsIso ((T₀).incl i.face j.data n) := ii
  rw [Tram.direct, e, Category.comp_id, Tram.back_eq iso]
  exact l.trans (r.symm le_rfl)

lemma wing_road [Service] {f} (r : (T₀).Road R i j f) :
    BP.Wing c (railPath g) G(i.data) G(j.data) i.tempo j.tempo f := by
  induction r with
  | edge k => exact o.wing_tile h c z k
  | refl s₀ => exact .id ((o.backed (stand h s₀)).valid ..)
  | trans _ _ x y => exact x.trans y
  | symm e _ x => exact x.symm e.ge

lemma walk [Service] [Theme.GrowLaw]
    (l : A.Fits β g F i) (r : A.Fits β g F j) (le : i.tempo ≤ j.tempo) :
    BP.Fly c (railPath g) G(i.data) G(j.data)
      ((D).walk x A g F i j) 1 :=
  (o.wing_road h c z ((h.tracks (bareLaw K c).toBasicLaw).road l r le)).fly

end Oath

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

namespace Kindle

variable {q : y.Buttons} {B : T.Patch} {u : Narrow y} {k : Shift x b y}
  {i : S.Pad U} {j : T.Pad V} {r : ℝ}
  (K₀ : Kindle k p q s B g F i j a t u)

include K₀

lemma end_backed : u.Backed V g a j.data q s := by
  obtain ⟨γ,w,o⟩ := K₀.oath
  exact o.backed (Oath.stand w.ground w.fits)

variable [Service] [BoostLaw] [BareLaw] [Theme.GrowLaw] [CableKit] [ShineLaw]

lemma dispatch (c z) (D : k.Delivers p q s B g F i j r) :
    BP.Fly c (railPath g) (t.gadget U g a i.data z) (u.gadget V g a j.data z)
      ((bareDepot K c).dispatch k B g F i j) r := by
  obtain ⟨γ,w,o⟩ := K₀.oath
  obtain ⟨n,N⟩ : ∃ n, k.Boarded B i n := ⟨_,D.board⟩
  have b₀ := D.fits N w
  have A₀ : Shine k p q s g a t u i.data (i.roll b n).data r :=
    ⟨D.air N, K₀.backed, o.backed (Oath.stand w.ground b₀),
      K₀.twinkles N⟩
  have e := (ShineLaw.forth c z A₀).trans (o.walk w.ground c z b₀ w.fits w.le)
  rw [mul_one] at e
  rw [D.eq (bareLaw K c) N]
  exact e

end Kindle

omit [Serre.Available] in
theorem pyreLaw [Service] [BoostLaw] [BareLaw] [Theme.GrowLaw] [CableKit]
    [ShineLaw] [SpreadLaw] : PyreLaw where
  trip c z fires k rows := by
    obtain ⟨G,h⟩ := SpreadLaw.takes c z ⟨fires.choir,k.end_backed,rows⟩
    exact ⟨_,_,_,_,_,_,_, k.dispatch c z fires.delivers, h, rfl,mul_one _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP
