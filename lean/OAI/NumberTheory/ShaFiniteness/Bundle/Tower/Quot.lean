module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Sub

/-! Quotient towers. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

/-- Descending additive maps. -/
theorem descend_add {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (hf : Function.Surjective f) (g : A →+ C)
    (k : ∀ x, f x = 0 → g x = 0) :
    ∃ u : B →+ C, ∀ x, u (f x) = g x := by
  choose r hr using hf
  have h : f.ker ≤ g.ker := fun {x} => k x
  exact ⟨f.liftOfRightInverse r hr ⟨g,h⟩, fun x => DFunLike.congr_fun (f.liftOfRightInverse_comp r hr ⟨g,h⟩) x⟩

namespace Sub
variable (U : T.Sub) {a b c d : ℝ}

def q : T →+ T ⧸ U.sg := QuotientAddGroup.mk' _

theorem qsurj : Function.Surjective U.q := QuotientAddGroup.mk'_surjective _
theorem qeq0 (x) : U.q x = 0 ↔ x ∈ U := QuotientAddGroup.eq_zero_iff _
theorem qeq (x y) : U.q x = U.q y ↔ x-y ∈ U := by rw [← sub_eq_zero, ← map_sub,qeq0]

def qSuf (a) := (T.suf a).map U.q

theorem q_mem {x} (h : x ∈ T.suf a) : U.q x ∈ U.qSuf a :=
  AddSubgroup.mem_map.mpr ⟨x,h,rfl⟩

def qmap (a) : T.suf a →+ U.qSuf a :=
  (U.q.comp (T.suf a).subtype).codRestrict _ (fun x => U.q_mem x.property)


theorem qmap_surj : Function.Surjective (U.qmap a) := by
  intro y
  obtain ⟨x,hx,e⟩ := AddSubgroup.mem_map.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem qsee_ex (a b) :
    ∃ g : U.qSuf a →+ (U.piece a b).quot,
      ∀ x, g (U.qmap a x) = (U.piece a b).proj (T.see a b x) :=
  descend_add _ U.qmap_surj ((U.piece a b).proj.toAdd.comp (T.see a b)) fun x hx =>
    ((U.piece a b).proj_eq_zero _).mpr
      ⟨x,(U.qeq0 _).mp (congrArg Subtype.val hx),rfl⟩

def qsee (a b) := (U.qsee_ex a b).choose
theorem qsee_qmap (x) :
    U.qsee a b (U.qmap a x) = (U.piece a b).proj (T.see a b x) :=
  (U.qsee_ex a b).choose_spec x

theorem qsee_zero (x) : U.qsee a b x = 0 ↔ x.val ∈ U.qSuf b := by
  obtain ⟨x,rfl⟩ := U.qmap_surj x
  rw [qsee_qmap, Cut.proj_eq_zero]
  change _ ↔ U.q x ∈ U.qSuf b
  constructor
  · rintro ⟨y,hy,e⟩
    refine AddSubgroup.mem_map.mpr ⟨_,(T.see_eq_see ..).mp e.symm, ?_⟩
    rw [map_sub,(U.qeq0 _).mpr hy,sub_zero]
  · intro h
    rcases le_total b a with he|he
    · rw [(T.see_eq_zero x).mpr (T.anti he x.property)]; exact Cut.zero_mem _
    · obtain ⟨y,hy,e⟩ := AddSubgroup.mem_map.mp h
      let z : T.suf a := ⟨y,T.anti he hy⟩
      refine ⟨x-z, (U.qeq ..).mp e.symm, ?_⟩
      rw [map_sub,(T.see_eq_zero z).mpr hy,sub_zero]

theorem qsep (z) (h : ∀ a, z ∈ U.qSuf a) : z = 0 := by
  obtain ⟨x,rfl⟩ := U.qsurj z
  rw [qeq0]
  apply U.closed
  intro a
  obtain ⟨y,hy,e⟩ := AddSubgroup.mem_map.mp (h a)
  exact ⟨_,(U.qeq ..).mp e.symm, by simpa using hy⟩

theorem qcomplete (z : ℕ → T ⧸ U.sg) (h : ∀ n : ℕ, z (n+1) - z n ∈ U.qSuf n) :
    ∃ y, ∀ n : ℕ, y - z n ∈ U.qSuf n := by
  choose w hw e using fun n => AddSubgroup.mem_map.mp (h n)
  obtain ⟨x,hx⟩ := U.qsurj (z 0)
  let t : ℕ → T := Nat.rec x (fun n a => w n + a)
  have step n : t (n+1) = w n + t n := rfl
  have qt n : U.q (t n) = z n := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [step,map_add,e,ih,sub_add_cancel]
  obtain ⟨y,hy⟩ := T.complete t (fun n => by simpa [step] using hw n)
  exact ⟨U.q y, fun n => by simpa only [map_sub,qt] using U.q_mem (hy n)⟩

def qrun (s : ℝ) : T ⧸ U.sg →+ T ⧸ U.sg :=
  QuotientAddGroup.map _ _ (T.run s) (fun _ h => U.rolls s h)
theorem qrun_q (s) (x) : U.qrun s (U.q x) = U.q (T.roll s x) := rfl

theorem qslide (s a b) :
    ∃ f, M.Semi s (U.piece a b).quot (U.piece (a+s) (b+s)).quot f ∧
      ∀ x, f ((U.piece a b).proj x) =
        (U.piece (a+s) (b+s)).proj (T.slide s a b x) := by
  let g : M.twist s (T.bar a b) ⟶ₒ T.bar (a+s) (b+s) :=
    ⟨_,Motion.as_src.mp (T.semi_slide s a b)⟩
  let k : T.bar a b →+ _ := (U.piece _ _).proj.toAdd.comp g.toAdd
  obtain ⟨f,h⟩ := descend_add (U.piece a b).proj.toAdd (U.piece a b).proj_surjective k
    (fun x hx => ((U.piece _ _).proj_eq_zero _).mpr
      (U.slide_mem_piece s (((U.piece _ _).proj_eq_zero _).mp hx)))
  refine ⟨f, Motion.of_surj (U.piece _ _).proj (U.piece _ _).proj_surjective ?_, h⟩

  simp only [Obj.Hom.toAdd_apply] at h
  simp only [h]
  exact (T.semi_slide s a b).post (U.piece _ _).proj.isHom

@[implicit_reducible]
def quot : Tower M where
  α := T ⧸ U.sg
  suf := U.qSuf
  run := U.qrun
  anti _ _ h := AddSubgroup.map_mono (T.anti h)
  cover z := by
    obtain ⟨x,rfl⟩ := U.qsurj z
    obtain ⟨a,h⟩ := T.cover x
    exact ⟨a,U.q_mem h⟩
  sep := U.qsep
  complete := U.qcomplete
  run_zero z := by obtain ⟨x,rfl⟩ := U.qsurj z; rw [qrun_q,roll_zero]
  run_add s t z := by
    obtain ⟨x,rfl⟩ := U.qsurj z
    rw [qrun_q,qrun_q,qrun_q,roll_roll]
  run_mem s := by
    intro x a h
    obtain ⟨_,k,rfl⟩ := AddSubgroup.mem_map.mp h
    rw [qrun_q]
    exact U.q_mem (T.roll_mem _ k)
  bar a b := (U.piece a b).quot
  see := U.qsee
  surj a b := by
    intro z
    obtain ⟨y,rfl⟩ := (U.piece a b).proj_surjective z
    obtain ⟨x,rfl⟩ := T.surj _ _ y
    exact ⟨_,U.qsee_qmap x⟩
  see_eq_zero := U.qsee_zero
  trim_ex ha hb := by
    refine ⟨(T.trim ha hb).quotMap _ _ (U.trim_map_piece ha hb), fun z => ?_⟩
    obtain ⟨x,rfl⟩ := U.qmap_surj z
    rw [qsee_qmap,Obj.Hom.quotMap_proj,trim_see,← qsee_qmap]
    rfl
  slide_ex s a b := by
    obtain ⟨f,h,e⟩ := U.qslide s a b
    refine ⟨f,h,fun z => ?_⟩
    obtain ⟨x,rfl⟩ := U.qmap_surj z
    rw [qsee_qmap,e,slide_see,← qsee_qmap]
    rfl

def proj : T ⟶ₜ U.quot :=
  ⟨U.q, fun _ _ => rfl, Safe.aligned fun _ _ =>
    ⟨(U.piece _ _).proj, fun x => ⟨U.q_mem x.property,(U.qsee_qmap x).symm⟩⟩⟩

theorem proj_surjective : Function.Surjective U.proj := U.qsurj
@[simp] theorem proj_eq_zero (x) : U.proj x = 0 ↔ x ∈ U := U.qeq0 x

theorem mem_quot_suf {z} : z ∈ U.quot.suf a ↔ ∃ x ∈ T.suf a, U.proj x = z := .rfl

theorem rolls_proj {G : AddSubgroup T} {s}
    (h : ∀ ⦃x⦄, x ∈ G → T.roll s x ∈ G) :
    ∀ ⦃z⦄, z ∈ G.map U.proj.toAdd → U.quot.roll s z ∈ G.map U.proj.toAdd := by
  rintro _ ⟨_,hx,rfl⟩
  exact ⟨_,h hx,rfl⟩


def quotLat (L : T.Lat) : U.quot.Lat where
  sg := L.sg.map U.proj.toAdd
  adm := L.adm.image _ (fun _ h => L.upper.choose_spec h) U.proj.safe
  lower := let ⟨a,h⟩ := L.lower; ⟨a,AddSubgroup.map_mono h⟩
  upper := let ⟨a,h⟩ := L.upper; ⟨a,AddSubgroup.map_mono h⟩
  rolls h := U.rolls_proj (L.rolls h)

theorem mem_quotLat {L} {z} :
    z ∈ U.quotLat L ↔ ∃ x ∈ L, U.proj x = z := .rfl

theorem proj_mem_image {V : T.Sub} (h : U ≤ V) (x) :
    U.proj x ∈ V.sg.map U.proj.toAdd ↔ x ∈ V := by
  constructor
  · rintro ⟨y,hy,e⟩
    simpa using V.add_mem (h ((U.qeq x y).mp e.symm)) hy
  · exact fun hx => ⟨_,hx,rfl⟩

def quotSub (V : T.Sub) (h : U ≤ V) : U.quot.Sub where
  sg := V.sg.map U.proj.toAdd
  rolls s := U.rolls_proj (V.rolls s)
  adm := by
    intro a b
    refine ⟨(U.piece a b).proj.map (V.piece a b), fun z => ?_⟩
    rw [Obj.Hom.mem_map]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨U.qmap a x,⟨_,hx,rfl⟩, U.qsee_qmap x⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,rfl⟩ := U.qmap_surj y
      exact ⟨_,⟨x,(U.proj_mem_image h _).mp hy,rfl⟩,(U.qsee_qmap x).symm⟩
  closed z k := by
    obtain ⟨x,rfl⟩ := U.proj_surjective z
    rw [proj_mem_image _ h]
    apply V.closed
    intro a
    obtain ⟨y,hy,k⟩ := k a
    obtain ⟨w,hw,e⟩ := U.mem_quot_suf.mp k
    exact ⟨x-w, (U.proj_mem_image h _).mp (by simpa [map_sub,e] using hy), by simpa using hw⟩

@[simp] theorem proj_mem_quotSub {V h} {x} :
    U.proj x ∈ U.quotSub V h ↔ x ∈ V := U.proj_mem_image h x

end OAI.NumberTheory.ShaFiniteness.Tower.Sub
