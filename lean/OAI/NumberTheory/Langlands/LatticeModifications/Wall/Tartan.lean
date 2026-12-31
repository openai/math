module

public import OAI.NumberTheory.Langlands.CrochetRuffle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Copper
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Divest
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-!
# CT raw thread

The roof is furnished with a charge character; a halo shop's price
horizon will descend. Read its receipt at a close full lift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

namespace Model.Pictorial

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
  {X : Model O T} {h : (1 : ℕ∞) ≤ O.level} {P : X.Pictorial h} {j : S.Panel}

abbrev toSp (M : Model O T) : GD.Map M.special.gd M.gd M.spIncl := M.farm.gdSp

def planeFare (P : X.Pictorial h) (j : S.Panel) (desk : EPicR (S.gd 1)) :
    EPicR X.special.gd :=
  EPicR.pull (X.special.lowMap h) (desk + EPicR.cls (S.panelLine j)) +
    EPicR.pull (toSp X) (EPicR.cls (P.Line j))

namespace Arcade

variable (a : P.Arcade j) {ℓ : ℕ} (l : (ℓ : ℕ∞) ≤ O.level)

abbrev roofX := a.roof X.spIncl
abbrev ρ := a.roofMap X.spIncl
abbrev roofG := X.special.gd.restrict a.ρ
abbrev roofπ := X.special.gd.restrictMap a.ρ
abbrev low := a.ρ ≫ X.special.low l
abbrev onRoof := a.roofπ.trans (X.special.lowMap l)

structure Flies (H : S.Halo j a.roofG) (m : (1 : ℕ∞) ≤ ℓ) : Prop where
  flies : H.Flies ((a.onRoof l).trans (S.forgetMap m)).arr
  v {A} (y : a.roofX A) : H.v y = P.wireV j a ((a.eave _).app y)
  bill (d) :
    EPicR.pull (a.onRoof l) (EPicR.pull (S.forgetMap m) d) - EPicR.cls H.charge.line =
      EPicR.pull a.roofπ (P.planeFare j d)

lemma flies (m : (1 : ℕ∞) ≤ ℓ) (rank : S.RankOne) :
    ∃ H, a.Flies l H m := by
  obtain ⟨H,hv,hc,hf⟩ := P.halo j a (a.roofπ.trans (toSp X))
    (a.eave _) (a.roof_comm _) rank
  refine ⟨H,?_,hv,?_⟩
  · have low : X.special.low l ≫ S.forget m = X.special.low h := by
      ext _ x : 2
      exact S.forget_forget ..
    have he : (X.special.lowMap l).arr ≫ (S.forgetMap m).arr = (X.special.lowMap h).arr :=
      (congrArg GD.Map.arr ((X.special.equivariant_low l).gd_trans
        (S.equivariant_forget m))).symm.trans (Reframe.Equivariant.gd_congr _ _ low)
    change H.Flies (a.roofπ.arr ≫ (X.special.lowMap l).arr ≫ (S.forgetMap m).arr)
    rw [he, ← P.sp]
    exact hf
  · intro d
    have pull : EPicR.pull ((toSp X).trans P.toOne) = EPicR.pull (X.special.lowMap h) := by
      refine pull_eq_of_arr ?_ P.sp
      ext _ x : 2
      exact Darning.sheet_sp X h x
    rw [hc]
    unfold onRoof planeFare
    rw [EPicR.pull_comp,EPicR.pull_comp,EPicR.pull_comp,EPicR.pull_comp,
      ← EPicR.pull_comp (toSp X) P.toOne,pull,
      X.special.pull_low l,Darning.pull_forget,← X.special.pull_low h]
    simp only [map_add]
    abel

variable {β : Type} [PartialOrder β]

def inspection : Inspection X.farm.space where
  space := a.space
  charted := a.chart
  over := a.π
  ι := (S.fringeStep j).UpperIdx
  finite := inferInstance
  coord i _ y := P.wireV j a y i
  map i _ _ φ y := (P.wireV_map j a φ y i).symm

def lens := a.inspection.lens (X := X.farm) (a.π ≫ X.map ≫ O.base ≫ S.forget l)

lemma thread [PerfectLocal R.p X.special.space]
    {v : Vein a.roofG β} (valid : v.Valid) (horizon : EPicR X.special.gd)
    (bill : v.horiz = EPicR.pull a.roofπ horizon) :
    ∃ t : Spool.Thread X.farm β, t.vein.horiz = horizon ∧
      Set.range t.vein.sig ⊆ Set.range v.sig ∧
      ∀ {F : FieldOver R.toGround} {r} (hr : 0 < r)
        (x : X.space F.ring) (y : S.atlas ⊤ F.ring),
        (X.map ≫ O.base ≫ S.forget l).app x = (S.forget le_top).app y →
        ∀ (e : (P.Line j).val.Frame x) hx hx',
          t.offers ⟨F.valEnv hr,x,hx,hx'⟩ (fun b w d =>
            ∃ (z : a.roofX F.ring) (y' : S.atlas ⊤ F.ring),
              (a.low l).app z = (S.forget le_top).app y' ∧
              Shape.Matrices.Near F.osc (.const (r*d)) (S.full y) (S.full y') ∧
              (∀ i, ‖P.wireV j a ((a.eave _).app z) i - P.v x j e i‖ ≤ Real.exp (-(r*d))) ∧
              b = v.sig (point z ⊥) ∧ w = v.pay (F.valEnv hr) z) := by
  have zar := a.roof_zar X.spIncl (P.sur j)
  obtain ⟨u,hu,huh,hs,hp⟩ := valid.descend
    (X.special.gd.ff_restrict _) zar horizon bill.symm
  refine ⟨⟨u,hu,a.lens l⟩, huh, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := zar.fpqc.pt x
    exact ⟨y,(hs y).symm⟩
  · intro F r hr x y hxy e hx hx'
    obtain ⟨w,rfl,hw⟩ := P.wireV_lift j a x e
    refine ⟨w,rfl,?_⟩
    intro d hd b hb c hc
    change X.spIncl.app c = a.π.app b at hc
    obtain ⟨hn,y',h',hn'⟩ := Inspection.Near.lens (hr := hr) (q := a.inspection)
      (eye := (a.π ≫ X.map ≫ O.base ≫ S.forget l)) hd hb y hxy.symm
    obtain ⟨z,rfl,rfl⟩ := a.roof_perfect X.spIncl (A := F.ring) c b hc
    refine ⟨z,y',?_,hn',?_,hs (point z ⊥),hp (F.valEnv hr) z⟩
    · rw [h']
      exact ((congrArg (X.map ≫ O.base ≫ S.forget l).app hc.symm).trans
        (Darning.sheet_sp X l _)).symm
    · rw [← hw]
      exact hn.norm


end Arcade
end Model.Pictorial

open FieldSetup BankSpec Hasse Shape

variable {F : Type} [Field F] [NumberField F] {K : FieldSetup F}
  {p : Nat.Primes} {l : K.Scope p} {I : Type} [Fintype I] [DecidableEq I]
  {S : Shape (l.roster I)} {i : I} {aux : Option (S.profile i).Aux}
  {d : (S.profile i).Desk aux}
  {n b D m : ℕ} {f : ((S.profile i).spec aux).shelf (Fin n)}

lemma Shape.Shop.Receipt.tender
    {Y : Space (l.roster I).k} {G : GD Y} {ℓ : ℕ∞}
    {g : Y ⟶ S.atlas ℓ} {B : G.Map (S.gd ℓ) g} {s : Shop B i d m}
    {v : Vein G (Sig b n)} (h : s.Receipt D f v)
    (hD : (l.perm : Equiv.Perm K.Emb)^D = 1)
    {r} (hr : 0 < r) {C : Scene S l.field} {x : C.Framed} {t} {y : S.atlas ⊤ l.field.ring}
    (ht : 0 ≤ t) (htg : ∀ j, (C.tag j).α - p.val ∈ Tags.integralDepth p _ t)
    (hy : Shape.Matrices.Near (S := S) l.field.osc (.const t) (S.full x.pilot.data) (S.full y))
    (z : Y l.field.ring) (e : g.app z = (S.forget le_top).app y)
    (w : ((S.profile i).spec aux).Bank (FrameC p))
    (hw : Matches t w ((x i).bank d * ((S.profile i).spec aux).includeFrame (s.matrix z))) :
    Tender f D t w (v.sig (point z ⊥)) (r * v.pay (l.field.valEnv hr) z) := by
  refine ⟨s.voucher D z y,
    (Scene.Framed.sound_near ht htg hy d).facsimile_more rfl ht hD _ hw,
    h.margin z y e,?_⟩
  rw [← h.valid.rawEnv]
  have : PerfectRing l.field.rawEnv.R (l.roster I).p :=
    inferInstanceAs (PerfectRing l.field.ring (l.roster I).p)
  have : PerfectRing l.field.rawEnv.K (l.roster I).p :=
    inferInstanceAs (PerfectRing l.field.K (l.roster I).p)
  exact h.price l.field.rawEnv z y e


namespace Model.Pictorial.Arcade

variable {O : Layer S} {T : Trait S} {X : Model O T} {h : (1 : ℕ∞) ≤ O.level}
  {P : X.Pictorial h} {j : S.Panel} {ℓ : ℕ} {hl : (ℓ : ℕ∞) ≤ O.level}
  {a : P.Arcade j} {H : S.Halo j a.roofG}

lemma Flies.sell
    [ShopAPI (l.roster I)]
    [PerfectLocal (l.roster I).p X.special.space]
    [PerfectLocal (l.roster I).p X.special.gd.arr]
    (sale : Sale (l.roster I) D b ℓ (D * (m + S.thickness i + m)))
    (flies : a.Flies hl H sale.level_one)
    (s : Shop (a.onRoof hl) i d m)
    (cost : s.cost = H.charge.line.cls)
    (f : ((S.profile i).spec aux).shelf (Fin n)) :
    ∃ t : Spool.Thread X.farm (Sig b n),
      t.vein.horiz = P.planeFare j (S.deskClass i d) ∧
      (∃ v, s.Receipt D f v ∧ Set.range t.vein.sig ⊆ Set.range v.sig) ∧
      ∀ (C : Scene S l.field) (y : C.Framed) {r} (hr : 0 < r)
        (x : X.space l.field.ring),
        (X.map ≫ O.base ≫ S.forget hl).app x = (S.forget le_top).app y.pilot.data →
        ∀ (e : (P.Line j).val.Frame x) hx hx',
          t.offers ⟨l.field.valEnv hr,x,hx,hx'⟩ (fun σ money u =>
            ∃ z : a.roofX l.field.ring,
              (∀ k, ‖H.v z k - P.v x j e k‖ ≤ Real.exp (-(r*u))) ∧
              ∀ v ∈ Set.Icc 0 (r*u),
                (∀ j, (C.tag j).α - p.val ∈ Tags.integralDepth p _ v) →
                ∀ w, Matches (p := p) v w
                    ((y i).bank d * ((S.profile i).spec aux).includeFrame (s.matrix z)) →
                  Tender f D v w σ (r * money)) := by
  have : PerfectLocal (l.roster I).p a.roofG.arr := Crochet.restrict_perfect _ _ _
  obtain ⟨v,hv⟩ := ShopAPI.sell s f sale
  obtain ⟨t,ht,hs,h⟩ := a.thread hl hv.valid (P.planeFare j (S.deskClass i d))
    (by rw [hv.horiz,cost]; exact flies.bill _)
  refine ⟨t,ht,⟨v,hv,hs⟩,fun C y _ hr x hxy e _ _ =>
    Spool.Thread.offers_mono (h hr x _ hxy e _ _) ?_⟩
  rintro _ _ u _ ⟨z,_,he,hy,hn,rfl,rfl⟩
  refine ⟨z,by rw [flies.v]; exact hn, ?_⟩
  rintro v' ⟨h₀,h₁⟩ htg
  exact hv.tender sale.perm hr h₀ htg (hy.mono (fun _ _ => h₁)) z he

end Model.Pictorial.Arcade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
