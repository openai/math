module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Harbor
public import OAI.NumberTheory.Langlands.AG.Affine

/-! # Finite read with internal frames descended -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {l l' m n : ℕ}
  {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd}
  {k : S.Fits m l} {k' : r.dst.Fits m l'}
  (w : p.Wake e k k') (z : r.Hot) (t : S.Fits l n)

local notation "rope" => M.hawse p.one_le t.nat
local notation "top" => (p.one_le.trans t.nat)

def hoist : (M.bay top).space ⟶ z.harbor k.le :=
  pb.lift (rope ≫ (w.play z).map) (M.quayBay top ≫ S.bridge t) <| by
    have u : (w.play z).map ≫ z.pane _ = M.quayBay p.one_le ≫ z.old k := (w.play z).fst
    exact (congrArg (rope ≫ ·) u).trans <|
      (congrArg (· ≫ z.old k) (M.hawse_square p.one_le t.nat).w).trans
        (congrArg (M.quayBay top ≫ ·) (z.helm_bridge k t).symm)

def house : (M.bay top).space ⟶ z.haven t k.le :=
  pb.lift (w.hoist z t) (M.quayBay top) rfl

lemma house_base : w.house z t ≫ pb.snd .. = M.quayBay top := rfl

lemma hoist_equivariant [S.Tidy] :
    (M.halyard p.one_le t).Equivariant (z.signalFlag k.le) (S.curbMap t) (w.hoist z t) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro F a x ex
  obtain ⟨q,c,v,d⟩ := M.halyard_rule p.one_le t a x ex
  refine GD.Hitch.Lifts.unique z.oar_cart (pb.isPullback ..) ?_
    (z.signal_rule _ _ _ (by rw [GD.Map.src,ex]; rfl))
  refine ⟨?_,_,v.push (w.play z).actor,?_⟩
  · rw [GD.Map.tgt,q]; rfl
  · have rflg : (w.play z).actor.arr ≫ (z.oar m).arr =
        (M.quayMap p.one_le).arr ≫ (z.oldMap k).arr := (w.play z).fst_arr
    exact (congrArg (·.app c) rflg).trans
      ((congrArg (z.oldMap k).arr.app d).trans
        (congrArg (·.app a) (z.helm_arr k t).symm))

lemma house_mooring :
    w.house z t ≫ z.mooring k t = rope ≫ w.course ≫ pi.π _ z := rfl

variable [Subsingleton r.Hot]

lemma house_cart :
    ∃ b, IsPullback rope (w.house z t) w.map b ∧
      IsPullback b (pb.snd ..) (pb.snd ..) (S.forget t.le) := by
  let sq := M.hawse_square p.one_le t.nat
  let u := z.basin_slot k
  let v := z.mooring_pb k t
  let b := u.lift _ (pb.snd .. ≫ S.forget t.le) v.w
  have s : IsPullback b (pb.snd ..) (pb.snd ..) (S.forget t.le) :=
    v.of_right' u
  have comm : rope ≫ w.map = w.house z t ≫ b := by
    apply u.hom_ext
    · exact (congrArg (w.house z t ≫ ·) (u.lift_fst _ (pb.snd .. ≫ S.forget t.le) v.w)).symm
    · exact sq.w.trans (congrArg (w.house z t ≫ ·) s.w).symm
  exact ⟨b,.of_bot sq comm s,s⟩

lemma house_integral (i : IntegralMap w.map) : IntegralMap (w.house z t) :=
  (w.house_cart z t).elim fun _ h => i.base h.1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
