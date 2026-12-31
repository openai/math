module

public import OAI.NumberTheory.Langlands.Law.Pivot.API

/-!
# PP expense bounds, cutting down pivots
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
variable {C A : Ac.{0}}

namespace Binder

variable {F G : AF C A} [Abel A] {x : C}

def full (x : C) : Binder x := ⟨_,_,aid x,aid x⟩
def null (x : C) : Binder x := ⟨_,x,aid x,0⟩

theorem full_cut (F : AF C A) (x : C) : (full x).cut F = ⊤ := by
  simp [full,cut]

theorem null_cut (F : AF C A) (x : C) : (null x).cut F = ⊥ := by
  simp [null,cut]

theorem maps (V : Binder x) (t : AT F G) :
    V.cut F ≤ (t.app x).pull (V.cut G) := by
  rintro u ⟨v,hv⟩
  refine ⟨t.app _ v,?_⟩
  rw [← Mor.seq_apply,← Mor.seq_apply,← t.natural,← t.natural,Mor.seq_apply,Mor.seq_apply,hv]

end Binder

namespace Pivot

open CategoryTheory.Langlands

variable {F G : AF C A} [Abel A]

@[instance_reducible]
def shrink (v : Pivot F G) (K : Sb v.l) : Pivot F G :=
  ⟨v.x,_,v.r,K.incl ≫ₐ v.src,v.dst⟩

@[instance_reducible]
def delete (v : Pivot F G) (S : Sb v.r) : Pivot F G :=
  ⟨v.x,v.l,_,v.src,v.dst ≫ₐ S.proj⟩

variable [Measured A] [Tensor A] {v : Pivot F G} {d : ℝ}

theorem Low.mono (h : v.Low d) {c : ℝ} (l : c ≤ d) : v.Low c :=
  fun {_} V => (mul_le_mul_of_nonneg_right l ((len A).nonneg _)).trans (h V)

variable [TensorMeasured A]

theorem Low.left (h : v.Low d) : d ≤ len A v.l := by
  let V := Binder.null (packet v.x (tUnit A))
  have e := h V
  have k : V.on G = ⊥ := Binder.null_cut ..
  rw [len_tUnit,mul_one,expense,k,Mor.push_bot,Length.sb_bot,add_zero] at e
  let D := (v.src ▷ₐ tUnit A).pull (V.on F)
  refine e.trans ?_
  calc
    _ ≤ (len A).sb D + len A D.quot := le_add_of_nonneg_left ((len A).nonneg _)
    _ = _ := by rw [Length.sb_add_quot,len_tObj,len_tUnit,mul_one]

theorem Low.right (h : v.Low d) : d ≤ len A v.r := by
  let V := Binder.full (packet v.x (tUnit A))
  have e := h V
  have k : V.on F = ⊤ := Binder.full_cut ..
  have m := (len A).sb_add_quot (⊤ : Sb (v.l ⊗ₒ tUnit A))
  rw [Length.sb_top,add_eq_left] at m
  rw [len_tUnit,mul_one,expense,k,Mor.pull_top,m,zero_add] at e
  exact (e.trans ((len A).sb_le _)).trans (by rw [len_tObj,len_tUnit,mul_one])

omit [Tensor A] [TensorMeasured A] in
private theorem cap {X Y : A} (f : Mor X Y) (D : Sb X) (E : Sb Y)
    (h : D ≤ f.pull E) :
    (len A).rk f ≤ len A D.quot + (len A).sb E := by
  have m := (len A).sb_mono (Mor.push_le_iff.mpr h)
  have k := (len A).sb_mono (inf_le_right : D ⊓ f.ker ≤ _)
  linarith only [m,k,(len A).sb_push_add f D,(len A).sb_add_quot D,(len A).ker_add_rk f]

theorem low_points (t : AT F G) (v : Pivot F G) : v.Low (points t v) := by
  intro a V
  rw [points,mul_comm,← (tRight_scales a).rk_mul,expense]
  apply cap
  change _ ≤ ((v.src ≫ₐ t.app _ ≫ₐ v.dst) ▷ₐ a).pull _
  rw [wr_seq,wr_seq,Mor.seq_pull,Mor.seq_pull]
  exact fun u hu => ⟨_, V.maps (spin.lift t) hu,rfl⟩

private theorem codim {X : A} (K : Sb X) (a : A) (D : Sb (X ⊗ₒ a)) :
    len A D.quot ≤ len A ((K.incl ▷ₐ a).pull D).quot + len A K.quot * len A a := by
  let f := K.incl ▷ₐ a
  have m : f.Monic := (tRight_exact a).map_monic K.incl_monic
  have h := (len A).sb_push_monic m (f.pull D)
  rw [Mor.push_pull] at h
  have b := (len A).sb_mono (inf_le_left : D ⊓ f.range ≤ _)
  have p := (len A).sb_add_quot (f.pull D)
  have q := (len A).sb_add_quot D
  rw [len_tObj] at p q
  have r : len A K.obj + len A K.quot = len A X := (len A).sb_add_quot K
  rw [← r,add_mul] at q
  change _ ≤ len A (f.pull D).quot + _
  linarith only [p,q,h,b]

theorem Low.shrink (h : v.Low d) (K : Sb v.l) :
    (v.shrink K).Low (d - len A K.quot) := by
  intro a V
  let W : Binder (packet v.x a) := V
  have m := codim K a ((v.src ▷ₐ a).pull (W.on F))
  rw [sub_mul,sub_le_iff_le_add]
  refine (h W).trans ?_
  change _ ≤ len A (((K.incl ≫ₐ v.src) ▷ₐ a).pull (W.on F)).quot + _ + _
  rw [wr_seq,Mor.seq_pull,add_right_comm,expense]
  exact add_le_add_left m _

private theorem image_loss {X : A} (S : Sb X) (a : A) (D : Sb (X ⊗ₒ a)) :
    (len A).sb D ≤ (len A).sb ((S.proj ▷ₐ a).push D) + (len A).sb S * len A a := by
  let f := S.proj ▷ₐ a
  have h := (len A).ker_add_rk f
  have r : (len A).rk f = len A a * len A S.quot :=
    ((tRight_scales a).rk_mul _).trans (by rw [Length.rk_proj])
  rw [r,mul_comm,len_tObj,← (len A).sb_add_quot S,add_mul] at h
  change _ ≤ (len A).sb (f.push D) + _
  linarith only [h,(len A).sb_push_add f D,
    (len A).sb_mono (inf_le_right : D ⊓ f.ker ≤ _)]

theorem Low.delete (h : v.Low d) (S : Sb v.r) :
    (v.delete S).Low (d - (len A).sb S) := by
  intro a V
  let W : Binder (packet v.x a) := V
  rw [sub_mul,sub_le_iff_le_add]
  refine (h W).trans ?_
  change _ ≤ _ + (len A).sb (((v.dst ≫ₐ S.proj) ▷ₐ a).push (W.on G)) + _
  rw [wr_seq,Mor.seq_push,add_assoc,expense]
  exact add_le_add_right (image_loss ..) _

end Pivot
end OAI.NumberTheory.Langlands.Law
