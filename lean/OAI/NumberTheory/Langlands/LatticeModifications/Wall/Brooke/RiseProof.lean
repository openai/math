module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeRise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
public import OAI.NumberTheory.Langlands.AG.Cup.Tether.SlipSquare
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Rising transformations on the total and special spaces
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

open Cup

namespace Brooke

variable {R : Roster} {S : Shape R} {O O' : Layer S} (f : O'.Map O)

include f in
lemma pos_lift [NeZero O.level] : NeZero O'.level :=
  ⟨Nat.ne_of_gt ((Nat.pos_of_ne_zero (NeZero.ne O.level)).trans_le
    (ENat.natCast_le_natCast.mp f.le))⟩

lemma total_comm :
    O'.base ≫ S.forget f.le = f.map ≫ O.base :=
  hom_ext fun _ x => (f.base x).symm

lemma t_comm (h : f.e = 1) : f.map ≫ O.t = O'.t := by
  ext A x
  erw [comp_app,f.t,h,R.ram_one]

lemma sp_pull (h : f.e = 1) :
    IsPullback O'.spIncl f.sp f.map O.spIncl := by
  refine .of_bot ?_ rfl (fibre_pb O).flip
  rw [t_comm f h]
  exact (fibre_pb O').flip

section
variable (S) {l m : ℕ} (h : (m : ℕ∞) ≤ l)

def skein : Strand S l ⟶ Strand S m :=
  prod.lift (prod.fst ..) (prod.snd .. ≫ S.forget h)

lemma skein_pb : IsPullback (prod.snd ..) (skein S h) (S.forget h) (prod.snd ..) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y h₁ h₂
    have hh := congrArg Prod.fst h₂
    exact Prod.ext hh h₁
  · intro A x y e
    exact ⟨(y.1, x), rfl, Prod.ext rfl e⟩
end

lemma skein_comm (h : f.e = 1) :
    O'.forget ≫ skein S f.le = f.map ≫ O.forget :=
  (prod.isPullback ..).hom_ext (t_comm f h).symm (total_comm f)

variable [Sound R] [ChartDimAPI R.k] [MiniEtaleAPI R.k]
variable [NeZero O.level] [NeZero O'.level]

omit [MiniEtaleAPI R.k] in
lemma forget_rep : PQPRep (S.forget f.le) :=
  (Bay.raw S O'.level).rep (Bay.raw S O.level).charted _

lemma sp_square (ho : O.Valid) (ho' : O'.Valid) :
    Tether.SlipSquare f.spBase_comm (S.overhead O.level - S.overhead O'.level) where
  source := sp_charted ho'
  target := sp_charted ho
  rep := forget_rep f
  room := Sound.room S f.le
  gap t i hi _ := by
    have hu := (sp_mini ho).base (sp_charted ho)
      (Bay.raw ..).charted (Bay.raw ..).charted t.flip
    exact .of_comp (by rw [hi]; exact sp_mini ho') hu
      ((Sound.room S f.le).charted t (sp_charted ho))

lemma total_square (ho : O.Valid) (ho' : O'.Valid) (h : f.e = 1) :
    Tether.SlipSquare (total_comm f) (S.overhead O.level - S.overhead O'.level) where
  source := ho'.charted
  target := ho.charted
  rep := forget_rep f
  room := Sound.room S f.le
  gap {W u v} t i hi hv := by
    have s := skein_pb S f.le
    let a := s.lift u (v ≫ O.forget) t.w
    have ae : a ≫ prod.snd .. = u := s.lift_fst ..
    have p : IsPullback a v (skein S f.le) O.forget :=
      .of_right (by rw [ae]; exact t) (s.lift_snd ..) s
    have ha := (mini ho).base ho.charted (Bay.strand ..).charted (Bay.strand ..).charted p.flip
    have eq : i ≫ a = O'.forget := by
      apply s.hom_ext
      · rw [Category.assoc,ae,hi]; rfl
      · rw [Category.assoc,p.w,← Category.assoc,hv,skein_comm f h]
    exact .of_comp (by rw [eq]; exact mini ho') ha ((Sound.room S f.le).charted t ho.charted)

end Brooke

namespace Brooke

variable {R : Roster} {S : Shape R} {O O' : Layer S} (f : O'.Map O)
variable [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]

abbrev total (β : Op (S.forget f.le)) : Tether f.map :=
  Tether.slip (total_comm f) β

lemma total_sp (β : Op (S.forget f.le))
    {X X' : Space R.k} {x : X ⟶ O.space} {x' : X' ⟶ O'.space}
    {y : X ⟶ O.sp} {y' : X' ⟶ O'.sp} {r : X' ⟶ X}
    (s : IsPullback x' r f.map x) (t : IsPullback y' r f.sp y)
    (e : x = y ≫ O.spIncl) (e' : x' = y' ≫ O'.spIncl) :
    (total f β).app s = (f.spTether β).app t := by
  subst x x'
  exact Tether.slip_congr (total_comm f) f.spBase_comm β s t rfl rfl

variable [Sound R] [ChartDimAPI R.k] [MiniEtaleAPI R.k] [ECyAPI R.k]

theorem riseAPI : RiseAPI R where
  raw {S O} ho hm :=
    letI : NeZero O.level := ⟨hm.ne'⟩
    have hs := sp_charted ho
    have hv := (Bay.raw S O.level).charted
    have hb := sp_mini ho
    ⟨hs,hb,hb.room hs hv,hb.tether hs hv⟩
  rises {_ O _} f ho ho' hm :=
    letI : NeZero O.level := ⟨hm.ne'⟩
    letI := pos_lift f
    have h := sp_square f ho ho'
    { room := h.wide
      valid := h.valid
      via s hx _ _ t i e w := ⟨h.mini (s := s) ⟨_,_,_,t,_,e,w⟩ hx, fun hb => h.app hb s t i e w hx⟩ }

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
