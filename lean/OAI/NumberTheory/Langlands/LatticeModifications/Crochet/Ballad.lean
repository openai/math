module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crochet.MintPlane
public import OAI.NumberTheory.Langlands.LatticeModifications.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tartan
import OAI.NumberTheory.Langlands.LatticeModifications.CrochetDress
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Discretion

/-!
# Mint assembly at the plane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open AG _root_.CategoryTheory Wall FieldSetup Shape

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

universe u

private lemma family (V : Option S.clock.Aux → Type u)
    (t : ∀ k, a.Horizon false k → V k)
    (u v : ∀ j, V ((a.profile false).payor j)) :
    ∃ f : ∀ m : (Marks.twin a).Atom, V m.1,
      (∀ k w, f ((Marks.twin a).usual (Marks.first a) k w) = t k w) ∧
      (∀ j, f (Marks.away (buckleEquiv a j) false) = u j) ∧
      ∀ j, f (Marks.away (buckleEquiv a j) true) = v j := by
  let changeV (w : ∀ j, V (buckleEquiv a j).1) : ∀ k : a.Buckle, V k.1 :=
    (Equiv.piCongrLeft (fun k : a.Buckle => V k.1) (buckleEquiv a)) w
  let seats (k) (s : (Marks.twin a).Side) : a.Horizon s k → V k :=
    (Finset.mem_singleton.mp s.2).symm ▸ t k
  refine ⟨fun m => Marks.casesAtom _ m (fun s k w => seats k s w)
    (fun _ k i lane => cond lane (changeV v ⟨k,i⟩) (changeV u ⟨k,i⟩)), fun _ _ => rfl,
    fun j => ?_,fun j => ?_⟩
  · exact Equiv.piCongrLeft_apply_apply _ _ _ _
  · exact Equiv.piCongrLeft_apply_apply _ _ _ _

variable {h : Neutral l.perm (a.profile false).word}
  {O : Layer (a.one false h)} {T : Trait (a.one false h)}
  {X : Model O T} {h₁ : (1 : ℕ∞) ≤ O.level}
  (P : X.Pictorial h₁) (b : ℕ) {D ℓ : ℕ} (level : (ℓ : ℕ∞) ≤ O.level)

private structure StagePose where
  r : ℝ
  hr : 0 < r
  x : X.space l.field.ring
  C : Scene (a.one false h) l.field
  y : C.Framed
  hy : (X.map ≫ O.base ≫ (a.one false h).forget level).app x =
    ((a.one false h).forget le_top).app y.pilot.data
  e : ∀ j, (P.Line ⟨(),j⟩).val.Frame x

private structure Tune (k : Option S.clock.Aux) where
  beat : Beat X.farm b k
  claim (s : StagePose P level) (hx hz) : Claim ⟨l.field.valEnv s.hr,s.x,hx,hz⟩ beat

variable {b}

private lemma plainTone [TagAPI (l.roster Unit)]
    (walk : Walkup X.farm) (deal : Deal l D b ℓ) {k} (d : (a.profile false).Desk k) :
    ∃ t : Tune P b level k,
      t.beat.horiz = X.farm.hrz ((a.one false h).deskMask () d) ∧
      ∀ s hx hz σ f u, (t.claim s hx hz).test σ f u →
        ∀ v ∈ Set.Icc 0 (s.r*u), ReadyTags s.C v →
          S.Receipt D v ((s.y ()).bank d) σ (s.r*f) := by
  obtain ⟨t,ht,h⟩ := ordinary deal (Darning.plain X level)
    (Darning.valid_plain _ _ (by exact_mod_cast deal.first) walk.chart) d
  exact ⟨⟨t, fun s hx hz =>
    ⟨_,h s.hr s.x s.y ⟨s.x,rfl,s.hy⟩ hx hz⟩⟩,ht,fun _ _ _ _ _ _ => id⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma shotTone [AmpleAPI] [ChartedAPI (l.roster Unit).k] [ShopAPI (l.roster Unit)]
    [PerfectLocal p.val X.special.space] [PerfectLocal p.val X.special.gd.arr]
    (walk : Walkup X.farm) (deal : Deal l D b ℓ) (j : (a.profile false).Panel) :
    ∃ t : Tune P b level ((a.profile false).payor j),
      t.beat.horiz = P.planeFare ⟨(),j⟩
        ((a.one false h).deskClass () ((a.profile false).struck j)) ∧
      ∀ s hx hz σ f u, (t.claim s hx hz).test σ f u →
        ∃ (v' : _ → l.field.ring) (m : ((a.profile false).shot j).Bank (AinfQ p (Cp p))),
          (∀ i, ‖v' i - P.v s.x _ (s.e j) i‖ ≤ Real.exp (-(s.r*u))) ∧
          (a.profile false).Extrudes j v' m ∧
          ∀ v ∈ Set.Icc 0 (s.r*u), ReadyTags s.C v →
            S.Receipt D v ((s.y ()).bank ((a.profile false).struck j) *
              ((a.profile false).shot j).includeFrame m) σ (s.r*f) := by
  have rank : (a.one false h).RankOne := by
    intro _ e he
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    change (((a.arr false).profile.word.get i).rank = 1)
    rw [(a.arr false).word_get]
    exact (a.arr false).rank_one _
  obtain ⟨arc⟩ : Nonempty (P.Arcade ⟨(),j⟩) := Arcade.build _ walk.chart _
  have sale := deal.sale h
  obtain ⟨H,flies⟩ := arc.flies level sale.level_one rank
  obtain ⟨shop,cost,ex⟩ := H.dress _ rank _ flies.flies
  obtain ⟨t,ht,⟨v,hv,sub⟩,claim⟩ := flies.sell sale shop cost
    (S.rack ((a.profile false).payor j)).numbered
  let e : Beat X.farm b ((a.profile false).payor j) := ⟨t,fun x => by
    obtain ⟨z,hz⟩ := sub (Set.mem_range_self (f := t.vein.sig) x)
    rw [← hz]
    exact hv.viable _⟩
  refine ⟨⟨e,fun s hx hz =>
    ⟨_,claim s.C s.y s.hr s.x s.hy (s.e j) hx hz⟩⟩,ht,?_⟩
  rintro s hx hz σ f u ⟨z,hn,c⟩
  exact ⟨_,_,hn,ex z,fun v' hv' htv => c v' hv' htv _ (.refl _)⟩

private lemma plane_pair (j : (a.profile false).Panel) :
    let hrz := X.farm.hrz
    let W := a.one false h
    let k := (a.profile false).payor j
    let d := (a.profile false).pred j
    let d' := (a.profile false).struck j
    let home := hrz (W.deskMask () (k := k) d')
    (show EPicR X.farm.special.gd from
      P.planeFare ⟨(),j⟩ (W.deskClass () d')) - home +
    (hrz (W.deskMask () d) - home) =
    EPicR.pull X.farm.gdSp (EPicR.cls (P.Line ⟨(),j⟩)) := by
  let W := a.one false h
  have hb : EPicR.cls (W.panelLine ⟨(),j⟩) =
      W.deskClass () ((a.profile false).struck j) -
        W.deskClass () ((a.profile false).pred j) :=
    ((a.profile false).sticker_struck _ (fun e => EPicR.cls (W.panelLine ⟨(),e⟩)) j).symm
  dsimp only
  rw [Model.Pictorial.planeFare, hb,
    X.farm.hrz_eq h₁,X.farm.hrz_eq h₁,
    price_deskMask,price_deskMask,map_add,map_sub]
  have alg (x y z : EPicR X.special.gd) : x+(x-y)+z-x+(y-x) = z := by abel
  exact alg _ _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma mintPlane (l : S.Scope p) [ChartedAPI (l.roster Unit).k] [AmpleAPI]
    [TagAPI (l.roster Unit)] [ShopAPI (l.roster Unit)] (law : VeinMixLaw) :
    MintPlane l where
  twin := by
    intro a h O T X perf perfarr walk h₁ P D b ℓ deal level
    choose t ht tc using fun k d => plainTone P level walk deal (k := k) d
    choose v hv vc using shotTone P level walk deal
    obtain ⟨song,normal,pred,shot⟩ := family (Tune P b level)
      (fun k w => t k ((a.profile false).seat w)) (fun j => t _ ((a.profile false).pred j)) v
    obtain ⟨u,hu,hs,hh,ha⟩ := chorus law walk (fun m => (song m).beat)
    refine ⟨u, hu, hs, ?_, ?_, ?_, ?_⟩
    · intro k w
      rw [hh]; dsimp only; rw [normal]
      exact ht ..
    · intro j
      rw [hh]; dsimp only; rw [pred]
      exact ht ..
    · intro j
      rw [Fintype.sum_bool,hh]
      dsimp only [Marks.home]
      rw [shot,pred,normal,hv,ht,ht,seat_struck]
      exact plane_pair P j
    · intro r hr x C y hy e hx hz
      let s : StagePose P level := ⟨r,hr,x,C,y,hy,e⟩
      refine hu.mono (ha hr x hx hz (fun m => (song m).claim s hx hz)) ?_
      intro sig _ f d _ c
      refine ⟨?_,fun j => ⟨?_,?_⟩⟩
      · intro t' ht' htv k w
        have q := c ((Marks.twin a).usual (Marks.first a) k w)
        rw [normal] at q
        exact tc _ _ s hx hz _ _ _ q t' ht' htv
      · have q := c (Marks.away (buckleEquiv a j) false)
        rw [pred] at q
        exact tc _ _ s hx hz _ _ _ q
      · have q := c (Marks.away (buckleEquiv a j) true)
        rw [shot] at q
        exact vc j s hx hz _ _ _ q

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet
