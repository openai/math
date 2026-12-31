module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.OverHallAPI.HallAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MixingAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Fork

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.LitCity.Valid

private lemma aux {G : Type*} [AddCommGroup G] [Module ℚ G] (q : ℚ) (x : G) :
    q • x = x + (q - 1) • x := by rw [sub_smul,one_smul]; abel

open AG Mint Filter Ordnance Setting Lab
variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ α I : Type} [Finite σ] [Preorder I]
    {T : Node.Tower R.k I} {C : City S σ T} [C.Flourishes]
    {L : LitCity A α C} {b : A.ChartBook σ} {a : I}
    [R.Valid] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    (v : L.Valid b) (port : A.D.Portrait)
    {j : ℕ} {ξ η ζ : (T.obj a).E}
    (market : C.Mixing)
include v port market

lemma equal' (eq : EO.part j ξ = EO.part j η) :
    (L.post a).Tunes b j ξ η .equal :=
  v.tunes port _ fun _ _ _ hx hy => market.agree hx hy eq

lemma scale' (q : ℚ) (eq : EO.part j ξ = q • EO.part j η) :
    (L.post a).Tunes b j ξ η (.scale q) :=
  v.tunes port _ fun _ _ _ hx hy =>
    market.mix (q-1) hx hy hy (eq.trans (aux q (EO.part j η)))

lemma mixes' (q : ℚ) (eq : EO.part j ξ = EO.part j η + q • EO.part j ζ) :
    (L.post a).Mixes b j ξ η ζ q := by
  intro y oy i r s t
  obtain ⟨d,k,m,h⟩ := market.mix (i := i) q r.voucher s.voucher t.voucher eq
  obtain ⟨z,hz,l,f,hl,e⟩ := v.terminate port oy m
  have g := f.blend h
  erw [← e,← e,← e] at g
  exact ⟨z,hz,l,l,l,hl,hl,hl,g⟩

end WT.LitCity.Valid

namespace WT
open AG Space Mint Lamp Ordnance Lab Setting Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ]
  {E : A.Edition σ} {H : A.Heat}
  {a : ℕ} {q : Eon} {i : R.I} {j : ℕ}
  [LandAPI S] [ChartedAPI R.k]

variable [ReelBase R] [Subsingleton R.I] [OverAPI R]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelWarm R] [R.Valid]
  (b : A.WTReady) (v : E.Valid) (hv : H.Valid) (s : E.Sends H)
  (D : Drape H.M)
  [MixingAPI.{1} R] {l} (k : 1 ≤ l)
  (le : A.floor ≤ l) (mi : H.min ≤ l) (bl : S.Bright l)

include b v hv s D le mi bl

variable [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [GlowAPI R]
  [CarryAPI R.toGround] [LugInk R]

lemma over_hall (y : Years S a l) :
    (overPost E H y.2.1 i (k.trans y.2.2) Unit).Hall E.chart := by
  obtain ⟨w,valid⟩ := OverAPI.city b.body v hv s i a k le mi bl Unit
  have m := (overCity E H i a k Unit).mixing (ReelWarm.rim D (heat_chart hv) i a bl k Unit)
  have mk := k.trans y.2.2
  have ml := le.trans y.2.2
  have mm := mi.trans y.2.2
  have post := OverAPI.post b.body v hv s y.2.1 i mk ml mm Unit
  refine ⟨post, over_enters b.body v hv s mm,
    fun e => valid.equal' (a := y) b.portrait m e,
    fun c e => valid.scale' (a := y) b.portrait m c e,
    fun c e => valid.mixes' (a := y) b.portrait m c e,
    fun j xi => ?_⟩
  obtain ⟨w',v'⟩ := OverAPI.city b.body v hv s i a k le mi bl Bool
  have m' := (overCity E H i a k Bool).mixing (ReelWarm.rim D (heat_chart hv) i a bl k Bool)
  have sm (c : Bool → Option Unit) := ink_ships (j := j) (k := mk) b.body v hv s ml mm xi c
  refine Post.issues_valid b.portrait post
    (OverAPI.post b.body v hv s y.2.1 i mk ml mm Bool).soon
    rfl rfl (sm Dye.all) (sm _) (sm _) ?_
  have ee := H.M.lug.ink_mix y.2.1 i mk
    (c := Dye.all) (d := Dye.side false) (e := Dye.side true) rfl rfl rfl rfl xi
  rw [← Rat.cast_one (α := ℂ)]
  exact v'.mixes' (a := y) b.portrait m' 1 (by rw [ee, map_add, one_smul])

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
