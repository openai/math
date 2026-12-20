module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Hom

/-! Observable and admissible predicates on towers. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {X Y : H.Obj}

/-- Locally observable open relation between T and a finite object. -/
def Reads (T : Tower M) (X : H.Obj) (P : T → X → Prop) : Prop :=
  ∀ a, ∀ᶠ b in atTop, ∃ U : (T.bar a b ×ₒ X).Cut,
    ∀ x : T.suf a, ∀ y, (T.see a b x, y) ∈ U ↔ P x y

/-- Admissible, not necessarily open. -/
def Adm (T : Tower M) (P : T → Prop) : Prop :=
  ∀ a b, (T.bar a b).IsCut fun z => ∃ x : T.suf a, P x ∧ T.see a b x = z

namespace Adm

variable {P Q : T → Prop}

def trace (h : T.Adm P) (a b : ℝ) : (T.bar a b).Cut := (h a b).cut

theorem mem_trace (h : T.Adm P) {a b : ℝ} {z : T.bar a b} :
    z ∈ h.trace a b ↔ ∃ x : T.suf a, P x ∧ T.see a b x = z := .rfl

theorem congr (h : T.Adm P) (e : ∀ x, P x ↔ Q x) : T.Adm Q :=
  (funext fun x => propext (e x)) ▸ h

theorem top : T.Adm (fun _ => True) := fun a b =>
  IsCut.trivial.congr fun z => by simpa using T.surj a b z


theorem bot : T.Adm (fun x => x = 0) := by
  intro a b
  refine IsCut.zero.congr fun _ => ?_
  constructor
  · rintro rfl; exact ⟨0,rfl,map_zero _⟩
  · rintro ⟨⟨_,_⟩,rfl,rfl⟩; exact map_zero _

theorem suf (d : ℝ) : T.Adm (· ∈ T.suf d) := by
  intro a b
  rcases le_total d a with h | h
  · refine IsCut.trivial.congr fun z => ?_
    obtain ⟨x,rfl⟩ := T.surj a b z
    exact iff_of_true trivial ⟨x,T.anti h x.property,rfl⟩
  · refine (T.trim h (le_refl b)).range.isCut.congr fun z => ?_
    rw [Obj.Hom.mem_range]
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := T.surj d b y
      rw [trim_see]
      exact ⟨_,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_, T.trim_see _ _ ⟨_,hx⟩⟩

theorem project (h : T.Adm P) {R} (r : T.Reads X R) (a : ℝ) :
    X.IsCut (fun y => ∃ x : T.suf a, P x ∧ R x y) := by
  obtain ⟨b,U,e⟩ := (r a).exists
  let V := ((T.bar a b).fst X).comap (h.trace a b) ⊓ U
  refine (((T.bar a b).snd X).map V).isCut.congr fun y => ?_
  rw [Obj.Hom.mem_map]

  constructor
  · rintro ⟨⟨z,y⟩,k,rfl⟩
    change z ∈ h.trace a b ∧ (z,y) ∈ U at k
    obtain ⟨x,hx,rfl⟩ := (h.mem_trace).mp k.1
    exact ⟨x,hx,(e x y).mp k.2⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨(_,y), ⟨h.mem_trace.mpr ⟨x,hx,rfl⟩,(e x y).mpr hy⟩, rfl⟩

theorem collect (h : T.Adm P) {R} (r : T.Reads X R)
    (a : ℝ) (bound : ∀ x y, P x → R x y → x ∈ T.suf a) :
    X.IsCut (fun y => ∃ x, P x ∧ R x y) :=
  (h.project r a).congr fun _ =>
    ⟨fun ⟨_,hx,hy⟩ => ⟨_,hx,hy⟩,
     fun ⟨x,hx,hy⟩ => ⟨⟨x,bound _ _ hx hy⟩,hx,hy⟩⟩

theorem reads {G : AddSubgroup T} (h : T.Adm (· ∈ G)) {a}
    (hlo : T.suf a ≤ G) : T.Reads X (fun x _ => x ∈ G) := by
  intro c
  filter_upwards [eventually_ge_atTop a] with d hd
  refine ⟨(Obj.fst ..).comap (h.trace c d), fun x _ => ?_⟩
  change T.see c d x ∈ h.trace c d ↔ _
  rw [mem_trace]

  constructor
  · rintro ⟨z,hz,e⟩
    have k := hlo (T.anti hd ((T.see_eq_see ..).mp e.symm))
    simpa using G.add_mem k hz
  · exact fun hx => ⟨x,hx,rfl⟩

theorem roll (h : T.Adm P) (s : ℝ) :
    T.Adm (fun y => ∃ x, P x ∧ T.roll s x = y) := by
  intro a b
  obtain ⟨c,rfl⟩ : ∃ c, c+s=a := ⟨_,sub_add_cancel a s⟩
  obtain ⟨d,rfl⟩ : ∃ d, d+s=b := ⟨_,sub_add_cancel b s⟩
  refine ((T.semi_slide s c d).image (h c d)).congr fun z => ?_
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [slide_see]; exact ⟨_,⟨_,hx,rfl⟩,rfl⟩
  · rintro ⟨⟨y,hy⟩,⟨x,hx,e⟩,rfl⟩
    change _ = y at e; subst y
    exact ⟨_, ⟨⟨x,(T.roll_mem_iff _).mp hy⟩,hx,rfl⟩, T.slide_see ..⟩

end Adm

namespace Reads
variable {P Q : T → X → Prop}

theorem congr (h : T.Reads X P) (e : ∀ x y, P x y ↔ Q x y) :
    T.Reads X Q :=
  (funext fun x => funext fun y => propext (e x y)) ▸ h


theorem and (h : T.Reads X P) (k : T.Reads X Q) :
    T.Reads X (fun x y => P x y ∧ Q x y) := fun a => by
  filter_upwards [h a,k a]
  rintro b ⟨U,u⟩ ⟨V,v⟩
  exact ⟨U ⊓ V, fun x y => Cut.mem_inf.trans (and_congr (u x y) (v x y))⟩

theorem arg (h : T.Reads X P) (f : Y ⟶ₒ X) :
    T.Reads Y (fun x y => P x (f y)) := fun a =>
  (h a).mono fun _ ⟨U,u⟩ => ⟨((Obj.id _).prodMap f).comap U, fun x y => u x (f y)⟩

theorem pre (h : T.Reads X P) {f} (hf : Safe S T f) :
    S.Reads X (fun x y => P (f x) y) := fun a => by
  obtain ⟨c,hc⟩ := (hf a).exists
  obtain ⟨d,U,u⟩ := (h c).exists
  filter_upwards [hc d]
  rintro b ⟨g,hg⟩
  refine ⟨(g.prodMap X.id).comap U, fun x y => ?_⟩
  obtain ⟨_,e⟩ := hg x
  change (g (S.see a b x), y) ∈ U ↔ _
  rw [e, u]

theorem post (h : T.Reads X P) (g : X ⟶ₒ Y) :
    T.Reads Y (fun x y => ∃ z, P x z ∧ g z = y) := fun a => by
  filter_upwards [h a]
  rintro b ⟨U,u⟩
  refine ⟨((Obj.id _).prodMap g).map U, fun x y => ?_⟩
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨⟨p,z⟩,k,e⟩
    change (p,g z) = (_,y) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨z,(u x z).mp k,rfl⟩
  · rintro ⟨z,k,rfl⟩
    exact ⟨_,(u x z).mpr k,rfl⟩

theorem cofinal (h : ∀ c, ∃ a ≤ c, ∃ b, ∃ U : (T.bar a b ×ₒ X).Cut,
    ∀ x : T.suf a, ∀ y, (T.see a b x, y) ∈ U ↔ P x y) : T.Reads X P :=
  fun c => by
    obtain ⟨a,ha,b,U,u⟩ := h c
    filter_upwards [eventually_ge_atTop b] with d hd
    refine ⟨((T.trim ha hd).prodMap X.id).comap U, fun x y => ?_⟩
    change (T.trim ha hd (T.see c d x), y) ∈ U ↔ _
    rw [trim_see, u]


theorem see (l r : ℝ) :
    T.Reads (T.bar l r) (fun x z => ∃ h, T.see l r ⟨x,h⟩ = z) := by
  apply cofinal
  intro c
  let a := min l c
  let b := max l r
  have ha : a ≤ l := min_le_left ..
  have hb : r ≤ b := le_max_right ..
  have hb' : l ≤ b := le_max_left ..
  refine ⟨a,min_le_right ..,b,
    ((T.trim ha le_rfl).prod (T.trim le_rfl hb)).range, fun x z => ?_⟩
  rw [Obj.Hom.mem_range]
  simp -index only [Obj.Hom.prod_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨y,e,rfl⟩
    obtain ⟨t,rfl⟩ := T.surj l b y
    rw [trim_see] at e ⊢
    have k := (T.see_eq_see ..).mp e.symm
    have hx : (x:T) ∈ T.suf l := by
      simpa using (T.suf l).add_mem (T.anti hb' k) t.property
    exact ⟨hx,(T.see_eq_see ..).mpr (T.anti hb k)⟩
  · rintro ⟨h,rfl⟩
    exact ⟨T.see l b ⟨x,h⟩, T.trim_see .., T.trim_see ..⟩

end Reads

theorem Adm.inter {P} (h : T.Adm P) {G : AddSubgroup T}
    (k : T.Adm (· ∈ G)) {d} (hlo : T.suf d ≤ G) :
    T.Adm (fun x => P x ∧ x ∈ G) := fun a b =>
  (h.project ((k.reads hlo).and (Reads.see a b)) a).congr fun _ =>
    ⟨fun ⟨x,hx,hg,_,e⟩ => ⟨x,⟨hx,hg⟩,e⟩,
     fun ⟨x,⟨hx,hg⟩,e⟩ => ⟨x,hx,hg,x.property,e⟩⟩

theorem Adm.image {P} (h : T.Adm P) (c : ℝ) (hb : ∀ x, P x → x ∈ T.suf c)
    {f} (hf : Safe T S f) :
    S.Adm (fun y => ∃ x, P x ∧ f x = y) := fun a b =>
  (h.project ((Reads.see a b).pre hf) c).congr fun z => by
    constructor
    · rintro ⟨x,hx,hf,e⟩
      exact ⟨_,⟨_,hx,rfl⟩,e⟩
    · rintro ⟨⟨y,hy⟩,⟨x,hx,e⟩,k⟩
      change _ = y at e
      subst y
      exact ⟨⟨x,hb x hx⟩,hx,hy,k⟩

end OAI.NumberTheory.ShaFiniteness.Tower
