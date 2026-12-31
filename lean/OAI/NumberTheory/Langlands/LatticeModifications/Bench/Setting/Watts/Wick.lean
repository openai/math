module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Tinsel
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!

Only internally visible arrows in the active bank. No fullness assumption.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts

open scoped Ac
open Thread

variable {I : Type} {U : UFrame I} {B : I → Bench} {s : Setting U B}
  [Serre.Available.{0}]
  (w : s.Watts) {a b : thread U B}

open Filter

abbrev active := w.zipper.active

lemma right_arr (f : Thread.Arr a b) (x) :
    w.active.wr (s.arr f) x = s.arr (Thread.right f x) := by
  apply (w.zipper.zip a x).hom_isIso.cancel_left.mp
  rw [w.zipper.zip_right,w.stage_aid]
  exact w.zip_arr x f

def reel (s : Setting U B) : Renderer U B s.see :=
  ⟨TFun.id _, s.arr⟩

lemma clasp (x y) : (reel s).clasp x y = aid _ := s.see.map_aid _

lemma genuine : (reel s).Genuine w.active :=
  ⟨s.same, s.seq, s.passive, fun f x => by
    erw [clasp,clasp,Mor.aid_seq,Mor.seq_aid]
    exact w.right_arr f x⟩

lemma left_arr (x) (f : Thread.Arr a b) :
    w.active.wl x (s.arr f) = s.arr (left x f) := by
  have h := w.genuine.left_sq x f
  erw [clasp,clasp,Mor.aid_seq,Mor.seq_aid] at h
  exact h

local notation "S" => rooms U B

def bank (r : (S).Region) : w.active.Bank where
  ok {x y} g := ∃ f : Thread.Arr x y, Supported r.rep f ∧ s.arr f = g
  map f := ⟨wire f, .of_forall fun _ => Stored.supports_passive .., s.passive f⟩
  seq := by
    rintro _ _ _ _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨thenDo f g, (h.and k).mono fun _ p => p.1.seq p.2, s.seq f g⟩
  wl := by
    rintro x _ _ _ ⟨f,h,rfl⟩
    exact ⟨_, h.mono fun _ p => p.wl _, (w.left_arr x f).symm⟩

lemma bank_cls (r) (g : Mor (s.see a) (s.see b)) :
    (w.bank (U.cls r)).ok g ↔ ∃ f : Thread.Arr a b, Supported r f ∧ s.arr f = g := by
  unfold bank Supported
  have e := U.cls_eq.mp (U.cls r).cls_rep
  constructor
  · rintro ⟨f,h,d⟩
    exact ⟨f,(h.and e).mono fun _ p => p.1.mono p.2.le, d⟩
  · rintro ⟨f,h,d⟩
    exact ⟨f,(h.and e).mono fun _ p => p.1.mono p.2.ge, d⟩

def vault : w.active.Vault S where
  bank := bank w
  mono {r t} h _ := by
    rw [← r.cls_rep, ← t.cls_rep] at h
    rintro _ _ ⟨f,hf,rfl⟩
    exact ⟨f, (hf.and ((U.cls_le _ _).mp h)).mono (fun _ p => p.1.mono p.2), rfl⟩
  tiny {r} _ := by
    rintro _ _ ⟨f,h,rfl⟩
    have i : ∀ᶠ i in U.f, ∃ t, (B i).S.Tiny t ∧ t ≤ r.rep i ∧ (B i).s.Supports t (f i) :=
      h.mono fun _ p => p.shrink
    obtain ⟨t,k⟩ := U.eventually_exists.mp i
    refine ⟨U.cls t,?_,(U.store_tiny _ _).mpr (k.mono fun _ p => p.1), (w.bank_cls _ _).mpr
      ⟨f,k.mono (fun _ p => p.2.2),rfl⟩⟩
    rw [← r.cls_rep]
    exact (U.cls_le _ _).mpr (k.mono fun _ p => p.2.1)
  commute := by
    rintro r t _ _ _ _ _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩ d
    rw [← r.cls_rep, ← t.cls_rep] at d
    rw [Active.Commute,right_arr,left_arr,left_arr,right_arr,← s.seq,← s.seq]
    apply s.same
    exact (h.and (k.and ((U.cls_disjoint _ _).mp d))).mono fun _ p => p.1.commute p.2.1 p.2.2

omit [Serre.Available] in
private lemma flip {C : Ac} [Abel C] [Measured C] {x y : C}
    (h : len _ x = len _ y) (f : Mor x y) (g) (e : f ≫ₐ g = aid _) : g ≫ₐ f = aid _ := by
  have i : (f ≫ₐ g).Monic := by rw [e]; exact (IsoA.refl _).hom_monic
  have k := (len_faithful C).monic_iff.mp i.of_seq
  have z := (len_faithful C).isIso_iff.mpr ⟨k,k.trans h⟩
  exact z.cancel_left.mp (by rw [← Mor.seq_assoc,e,Mor.aid_seq,Mor.seq_aid])

omit [Serre.Available] in
lemma split (b : Bench) {x y : b.N} {r} (hr : b.S.Bank r) (h : b.rank x ≤ b.rank y) :
    ∃ f : b.Arr x y, ∃ g, f ≫ₐ g = aid _ ∧ b.s.Supports r f ∧ b.s.Supports r g := by
  obtain ⟨z,d⟩ := b.has_rank _ (sub_nonneg.mpr h)
  have e : b.rank (bip x z) = b.rank y := by rw [b.rank_bip,d,add_sub_cancel]
  obtain ⟨i,s⟩ := b.iso_bank hr e
  refine ⟨_,_,?_,(b.s.supports_passive r bip.inl).seq s,
    s.inv.seq (b.s.supports_passive r bip.fst)⟩
  rw [Mor.seq_assoc,← Mor.seq_assoc i.hom,i.hom_inv,Mor.aid_seq,
    ← AF.map_seq,bip.inl_fst,AF.map_aid]

abbrev Below (a b : thread U B) :=
  ∀ᶠ i in U.f, (B i).rank (a.1 i) ≤ (B i).rank (b.1 i)

lemma isoBelow {r} (hr : (S).Bank r) (h : Below a b) (e : wt a = wt b) :
    ∃ i : IsoA (s.see a) (s.see b), w.vault.holds r i.hom ∧ w.vault.holds r i.inv := by
  rw [← r.cls_rep] at hr
  have k := ((U.store_bank _ _).mp hr).and h
  obtain ⟨f,hf⟩ := U.eventually_exists.mp (k.mono fun i p => split _ p.1 p.2)
  obtain ⟨g,hg⟩ := U.eventually_exists.mp hf
  have t : s.arr (x := a) (y := b) f ≫ₐ s.arr g = aid _ := by
    rw [← s.seq, ← AF.map_aid s.see, ← s.passive]
    apply s.same
    refine hg.mono fun i p => ?_
    exact p.1.trans ((B i).F.map_aid _).symm
  rw [← s.length,← s.length] at e
  exact ⟨⟨_,_,t,flip e _ _ t⟩,⟨f,hg.mono (fun _ p => p.2.1),rfl⟩,⟨g,hg.mono (fun _ p => p.2.2),rfl⟩⟩

def wick : s.Tinsel (thread U B) where
  rank := wt
  F := s.see
  action := w.stage
  zip := w.zipper
  active := w.active
  vault := w.vault
  render := reel s
  tie _ := IsoA.refl _

lemma deep : w.vault.Deep wt where
  unit := (weight _ _).one
  bip := (weight _ _).add
  width := width U B
  iso {a b _} hr e := by
    have q : Below a b ∨ Below b a := Ultrafilter.eventually_or.mp (.of_forall fun _ => le_total _ _)
    rcases q with h|h
    · exact w.isoBelow hr h e
    · obtain ⟨i,f,g⟩ := w.isoBelow hr h e.symm
      exact ⟨i.symm,g,f⟩

lemma clear : (reel s).Clear w.vault wt where
  toGenuine := w.genuine
  deep := w.deep
  rank_nn := (weight _ _).nonneg
  weight _ := rfl
  holds h := (w.bank_cls _ _).mpr ⟨_,h,rfl⟩
  lift _ := (w.bank_cls _ _).mp

lemma wickGood : w.wick.Good where
  clear := w.clear
  tie f := (Mor.seq_aid (s.arr f)).trans (Mor.aid_seq _).symm
  active := rfl
  scales := w.stage_scales

end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting.Watts
