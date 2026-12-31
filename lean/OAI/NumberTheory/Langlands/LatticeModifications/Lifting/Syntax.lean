module

public import OAI.NumberTheory.Langlands.EndpointPaths
public import OAI.NumberTheory.Langlands.Mor.Regular

/-!
# Cut families and endpoint syntax

An endpoint is the projection of a section of a sum of generators.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

variable {I : Type} {W H : Ac.{0}} [Abel H]

/-- A family of cuts on one wire. -/
structure Cut (F : I → AF W H) (X : W) where
  atIndex (i : I) : Sb (F i X)

namespace Cut

variable {F : I → AF W H} {X Y Z T : W}

instance : CoeFun (Cut F X) (fun _ => ∀ i, Sb (F i X)) := ⟨atIndex⟩

@[ext] theorem ext {u v : Cut F X} (h : ∀ i, u i = v i) : u = v := by
  cases u; cases v; exact congrArg mk (funext h)

instance : PartialOrder (Cut F X) :=
  PartialOrder.lift atIndex (fun _ _ h => ext (congrFun h))


def pull (u : Cut F Y) (f : Mor X Y) : Cut F X :=
  ⟨fun i => ((F i).map f).pull (u i)⟩

def push (u : Cut F X) (f : Mor X Y) : Cut F Y :=
  ⟨fun i => ((F i).map f).push (u i)⟩

theorem pull_pull (u : Cut F Z) (f : Mor X Y) (g : Mor Y Z) :
    (u.pull g).pull f = u.pull (f ≫ₐ g) :=
  ext fun i => by simp [pull,Mor.seq_pull]

theorem push_push (u : Cut F X) (f : Mor X Y) (g : Mor Y Z) :
    (u.push f).push g = u.push (f ≫ₐ g) :=
  ext fun i => by simp [push,Mor.seq_push]

@[simp] theorem pull_aid (u : Cut F X) : u.pull (aid X) = u :=
  ext fun i => by simp [pull]

theorem pull_mono {u v : Cut F X} (h : u ≤ v) (f : Mor Y X) :
    u.pull f ≤ v.pull f :=
  fun i => Mor.pull_mono _ (h i)

@[simp] theorem push_aid (u : Cut F X) : u.push (aid X) = u :=
  ext fun i => by simp [push]

theorem push_mono {u v : Cut F X} (h : u ≤ v) (f : Mor X Y) :
    u.push f ≤ v.push f :=
  fun i => Mor.push_mono _ (h i)


theorem push_iso (u : Cut F X) (e : IsoA X Y) : u.push e.hom = u.pull e.inv :=
  ext fun i => (inv_pull_eq _ ((F i).iso e)).symm


def Along (u : Cut F X) (v : Cut F Y) (f : Mor X Y) : Prop :=
  ∀ i, ((F i).map f).Sends (u i) (v i)

variable {u : Cut F X} {v : Cut F Y} {w : Cut F Z} {f : Mor X Y} {g : Mor Y Z}

theorem along_pull : u.Along v f ↔ u ≤ v.pull f :=
  forall_congr' fun _ => Mor.sends_iff_pull

theorem along_push : u.Along v f ↔ u.push f ≤ v :=
  forall_congr' fun _ => Mor.sends_iff_push

theorem into (u : Cut F X) (f : Mor X Y) : u.Along (u.push f) f :=
  along_push.mpr le_rfl

theorem out (u : Cut F Y) (f : Mor X Y) : (u.pull f).Along u f :=
  along_pull.mpr le_rfl

theorem along_aid {v : Cut F X} : u.Along v (aid X) ↔ u ≤ v := by
  rw [along_pull,pull_aid]

theorem refl (u : Cut F X) : u.Along u (aid X) := along_aid.mpr le_rfl

theorem zero (u : Cut F X) (v : Cut F Y) : u.Along v 0 :=
  fun _ => by rw [Mor.sends_iff_pull]; simp

theorem Along.add {f' : Mor X Y} (h : u.Along v f) (k : u.Along v f') :
    u.Along v (f+f') := fun i => by
  rw [AF.map_add, Mor.sends_iff_pull]
  exact (le_inf (along_pull.mp h i) (along_pull.mp k i)).trans (pull_add_le ..)

theorem Along.seq (h : u.Along v f) (k : v.Along w g) : u.Along w (f ≫ₐ g) :=
  fun i => by rw [AF.map_seq]; exact (h i).seq (k i)

theorem toPull : u.Along (w.pull g) f ↔ u.Along w (f ≫ₐ g) := by
  rw [along_pull,pull_pull,along_pull]

theorem ofPush : (u.push f).Along w g ↔ u.Along w (f ≫ₐ g) := by
  rw [along_push,push_push,along_push]


def plus (u : Cut F X) (v : Cut F Y) : Cut F (bip X Y) :=
  ⟨fun i => ((F i).map bip.fst).pull (u i) ⊓ ((F i).map bip.snd).pull (v i)⟩

theorem fst (u : Cut F X) (v : Cut F Y) : (u.plus v).Along u bip.fst :=
  along_pull.mpr fun _ => inf_le_left

theorem snd (u : Cut F X) (v : Cut F Y) : (u.plus v).Along v bip.snd :=
  along_pull.mpr fun _ => inf_le_right

theorem toPlus {k : Mor Z (bip X Y)} :
    w.Along (u.plus v) k ↔ w.Along u (k ≫ₐ bip.fst) ∧ w.Along v (k ≫ₐ bip.snd) := by
  refine ⟨fun h => ⟨h.seq (u.fst v), h.seq (u.snd v)⟩, fun h => along_push.mpr ?_⟩
  intro i
  exact le_inf (along_pull.mp (ofPush.mpr h.1) i) (along_pull.mp (ofPush.mpr h.2) i)

theorem inl (u : Cut F X) (v : Cut F Y) : u.Along (u.plus v) bip.inl := by
  rw [toPlus,bip.inl_fst,bip.inl_snd]
  exact ⟨u.refl,u.zero v⟩

theorem inr (u : Cut F X) (v : Cut F Y) : v.Along (u.plus v) bip.inr := by
  rw [toPlus,bip.inr_fst,bip.inr_snd]
  exact ⟨v.zero u,v.refl⟩

theorem ofPlus {k : Mor (bip X Y) Z} :
    (u.plus v).Along w k ↔ u.Along w (bip.inl ≫ₐ k) ∧ v.Along w (bip.inr ≫ₐ k) := by
  refine ⟨fun h => ⟨(u.inl v).seq h,(u.inr v).seq h⟩, fun h => ?_⟩
  rw [← bip.desc_eta k]
  exact ((u.fst v).seq h.1).add ((u.snd v).seq h.2)

theorem plus_mono {u' : Cut F X} {v' : Cut F Y} (hu : u ≤ u') (hv : v ≤ v') :
    u.plus v ≤ u'.plus v' :=
  fun i => inf_le_inf (Mor.pull_mono _ (hu i)) (Mor.pull_mono _ (hv i))

theorem pull_map (v : Cut F Z) (w : Cut F T) (f : Mor X Z) (g : Mor Y T) :
    (v.plus w).pull (bip.map f g) = (v.pull f).plus (w.pull g) := by
  refine eq_of_forall_le_iff fun h => ?_
  simp only [← along_aid, toPull, Mor.aid_seq, toPlus,bip.map_fst,bip.map_snd]

theorem push_map (u : Cut F X) (v : Cut F Y) (f : Mor X Z) (g : Mor Y T) :
    (u.plus v).push (bip.map f g) = (u.push f).plus (v.push g) := by
  refine eq_of_forall_ge_iff fun h => ?_
  simp only [← along_aid, ofPush, Mor.seq_aid, ofPlus,bip.inl_map,bip.inr_map]

variable (l : I → Length H ℝ)

def cost (u : Cut F X) (v : Cut F Y) (f : Mor X Y) (i : I) : ℝ :=
  defect (l i) (u i) (v i) ((F i).map f)

theorem cost_nonneg (u : Cut F X) (v : Cut F Y) (f : Mor X Y) (i) :
    0 ≤ cost l u v f i := defect_nonneg ..

theorem Along.cost_zero (h : u.Along v f) : cost l u v f = 0 :=
  funext fun i => defect_of_sends _ (h i)

theorem cost_seq (u : Cut F X) (v : Cut F Y) (w : Cut F Z) (f : Mor X Y) (g : Mor Y Z) :
    cost l u w (f ≫ₐ g) ≤ cost l u v f + cost l v w g := fun i => by
  rw [cost,AF.map_seq]
  exact defect_seq _ _ (v i) ..

theorem cost_pull (u : Cut F X) (w : Cut F Z) (f : Mor X Y) (g : Mor Y Z) :
    cost l u (w.pull g) f = cost l u w (f ≫ₐ g) := by
  funext i
  simp [cost,pull,defect_pull]

theorem cost_push (u : Cut F X) (w : Cut F Z) (f : Mor X Y) (g : Mor Y Z) :
    cost l (u.push f) w g = cost l u w (f ≫ₐ g) := by
  funext i
  simp [cost,push,defect_push]

def size (u : Cut F X) (i : I) := (l i).sb (u i)

theorem cost_inv (u : Cut F X) (v : Cut F Y) (e : IsoA X Y) :
    cost l v u e.inv = cost l u v e.hom + (size l v - size l u) :=
  funext fun i => defect_inv (l i) (u i) (v i) ((F i).iso e)


variable (a : Allow I)

/-- Along, with a given allowance for errors. -/
def Near (u : Cut F X) (v : Cut F Y) (f : Mor X Y) : Prop :=
  a.holds (cost l u v f)

theorem Along.near (h : u.Along v f) : u.Near l a v f := by
  rw [Near,h.cost_zero]
  exact a.zero

variable {l a}

namespace Near

theorem seq (h : u.Near l a v f) (k : v.Near l a w g) : u.Near l a w (f ≫ₐ g) :=
  a.mono (u.cost_nonneg l w _) (cost_seq l u v w f g) (a.add h k)

theorem add {f' : Mor X Y} (h : u.Near l a v f) (k : u.Near l a v f') :
    u.Near l a v (f + f') := by
  refine a.mono (u.cost_nonneg l v _) (fun i => ?_) (a.add h k)
  simp only [cost,AF.map_add]
  exact defect_add ..

theorem pull_iff : u.Near l a (w.pull g) f ↔ u.Near l a w (f ≫ₐ g) := by
  simp [Near,cost_pull]

theorem push_iff : (u.push f).Near l a w g ↔ u.Near l a w (f ≫ₐ g) := by
  simp [Near,cost_push]

theorem pull {s : Mor Z X} {t : Mor T Y} {k : Mor Z T}
    (h : u.Near l a v f) (e : k ≫ₐ t = s ≫ₐ f) :
    (u.pull s).Near l a (v.pull t) k := by
  rw [pull_iff,e]
  exact ((u.out s).near ..).seq h

theorem push {s : Mor X Z} {t : Mor Y T} {k : Mor Z T}
    (h : u.Near l a v f) (e : s ≫ₐ k = f ≫ₐ t) :
    (u.push s).Near l a (v.push t) k := by
  rw [push_iff,e]
  exact h.seq ((v.into t).near ..)

theorem map {t : Cut F T} {g : Mor Z T}
    (h : u.Near l a v f) (k : w.Near l a t g) :
    (u.plus w).Near l a (v.plus t) (bip.map f g) :=
  ((((u.fst w).near ..).seq h).seq ((v.inl t).near ..)).add
    ((((u.snd w).near ..).seq k).seq ((v.inr t).near ..))

end Near
end Cut

namespace Panel

variable {F : I → AF W H} (p : Panel F) (l : I → Length H ℝ)

/-- The cut associated to each object. -/
def on (X : W) : Cut F X := ⟨fun i => p.cut i X⟩

theorem on_plus (X Y) : p.on (bip X Y) = (p.on X).plus (p.on Y) := by
  apply le_antisymm
  · rw [← Cut.along_aid,Cut.toPlus,Mor.aid_seq,Mor.aid_seq]
    exact ⟨fun i => p.fst i X Y, fun i => p.snd i X Y⟩
  · rw [← Cut.along_aid,Cut.ofPlus,Mor.seq_aid,Mor.seq_aid]
    exact ⟨fun i => p.inl i X Y, fun i => p.inr i X Y⟩

def ofCuts (c : ∀ X, Cut F X)
    (h : ∀ X Y, c (bip X Y) = (c X).plus (c Y)) : Panel F where
  cut i X := c X i
  fst i X Y := by rw [h]; exact (c X).fst (c Y) i
  snd i X Y := by rw [h]; exact (c X).snd (c Y) i
  inl i X Y := by rw [h]; exact (c X).inl (c Y) i
  inr i X Y := by rw [h]; exact (c X).inr (c Y) i

theorem fault_eq {X Y} (f : Mor X Y) :
    p.fault l f = Cut.cost l (p.on X) (p.on Y) f := rfl

theorem gap_eq (X Y : W) :
    p.gap l X Y = Cut.size l (p.on Y) - Cut.size l (p.on X) := rfl

end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

variable {W : Ac.{0}} {X Y Z T : W}
open bip

/-- Admissible split projection (kernel summand exists). -/
def Admits (p : Mor X Y) : Prop :=
  ∃ (Z : W) (e : IsoA X (bip Y Z)), e.hom ≫ₐ fst = p

namespace Admits

theorem seq {p : Mor X Y} {q : Mor Y Z} (hp : Admits p) (hq : Admits q) :
    Admits (p ≫ₐ q) := by
  obtain ⟨_,e,rfl⟩ := hp
  obtain ⟨_,d,rfl⟩ := hq
  refine ⟨_,(e.trans (iso d (.refl _))).trans (assoc ..),?_⟩
  simp [iso,assoc]

private def pad (X : W) : IsoA X (bip X 0) where
  hom := inl
  inv := fst
  hom_inv := inl_fst ..
  inv_hom := by
    refine ext_in (by simp) ?_
    simp
    rw [← Mor.seq_aid snd,Mor.aid_zero,Mor.seq_zero]

theorem iso (e : IsoA X Y) : Admits e.hom :=
  ⟨_,e.trans (pad Y),by simp [pad]⟩

theorem proj (X Y : W) : Admits (bip.fst : Mor (bip X Y) X) :=
  ⟨_,.refl _,by simp⟩

theorem map {A : Ac.{0}} {p : Mor X Y} (hp : Admits p) (F : AF W A) :
    Admits (F.map p) := by
  obtain ⟨_,e,rfl⟩ := hp
  refine ⟨_,(F.iso e).trans (F.bipIso ..),?_⟩
  simp

private def shuffle (X Y Z T : W) :
    IsoA (bip (bip X Y) (bip Z T)) (bip (bip X Z) (bip Y T)) where
  hom := lift (bip.map fst fst) (bip.map snd snd)
  inv := lift (bip.map fst fst) (bip.map snd snd)
  hom_inv := by apply ext_in <;> apply ext_in <;> simp
  inv_hom := by apply ext_in <;> apply ext_in <;> simp

theorem plus {p : Mor X Y} {q : Mor Z T} (hp : Admits p) (hq : Admits q) :
    Admits (bip.map p q) := by
  obtain ⟨_,e,rfl⟩ := hp
  obtain ⟨_,d,rfl⟩ := hq
  exact ⟨_,(bip.iso e d).trans (shuffle ..),by simp [bip.iso,shuffle,map_seq_map]⟩


private def shear (f : Mor Y X) : IsoA (bip X Y) (bip X Y) where
  hom := lift (desc (aid X) f) snd
  inv := lift (desc (aid X) (-f)) snd
  hom_inv := by
    apply ext_in
    · apply ext_out <;> simp [lift_desc,Mor.seq_add]
    · simp
  inv_hom := by
    apply ext_in
    · apply ext_out <;> simp [lift_desc,Mor.seq_add]
    · simp

theorem sum (f : Mor Y X) : Admits (desc (aid X) f) :=
  ⟨Y,shear f,lift_fst ..⟩

theorem split {p : Mor X Y} (h : Admits p) : p.SplitEpi := by
  obtain ⟨_,e,rfl⟩ := h
  exact ⟨inl ≫ₐ e.inv, by simp⟩

end Admits


theorem split_id (X : W) : (aid X).SplitMono := ⟨_, Mor.seq_aid _⟩

theorem split_seq {f : Mor X Y} {g : Mor Y Z} (hf : f.SplitMono) (hg : g.SplitMono) :
    (f ≫ₐ g).SplitMono := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  exact ⟨s ≫ₐ r,by rw [Mor.seq_assoc,← Mor.seq_assoc g,hs,Mor.aid_seq,hr]⟩

theorem split_plus {f : Mor X Y} {g : Mor Z T} (hf : f.SplitMono) (hg : g.SplitMono) :
    (map f g).SplitMono := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  exact ⟨map r s,by rw [map_seq_map,hr,hs,map_aid]⟩

theorem split_map {A : Ac.{0}} {f : Mor X Y} (hf : f.SplitMono) (F : AF W A) :
    (F.map f).SplitMono := by
  obtain ⟨r,hr⟩ := hf
  exact ⟨F.map r,by rw [← AF.map_seq,hr,F.map_aid]⟩

theorem split_graph (f : Mor X Y) : (lift (aid X) f).SplitMono :=
  ⟨_,lift_fst ..⟩

variable {I : Type} {H : Ac.{0}} [Abel H] {F : I → AF W H}

theorem pull_fst (f : Mor X Y) (u : Cut F (bip Y Z)) :
    (u.push fst).pull f = (u.pull (map f (aid Z))).push fst := by
  apply le_antisymm
  · intro i x hx
    obtain ⟨y,hy,k⟩ := Mor.mem_push.mp (Mor.mem_pull.mp hx)
    let z : El ((F i) (bip X Z)) := (F i).map inl x + (F i).map inr ((F i).map snd y)
    have e : (F i).map (map f (aid Z)) z = y := by
      unfold z
      simp only [Mor.map_add, Mor.seq_assoc, ← Mor.seq_apply, ← (F i).map_seq, inl_map, inr_map,
        Mor.aid_seq]
      rw [(F i).map_seq,Mor.seq_apply,← k]
      simp only [← Mor.seq_apply, ← AF.map_seq, ← Mor.add_apply, ← AF.map_add,total]; simp
    exact Mor.mem_push.mpr ⟨z,Mor.mem_pull.mpr (e.symm ▸ hy),
      by
        simp only [z, Mor.map_add, ← Mor.seq_apply, ← AF.map_seq, Mor.seq_assoc,
          inl_fst,inr_fst]
        simp⟩
  · rw [← Cut.along_push,Cut.toPull,← map_fst (g := aid Z)]
    exact (u.out _).seq (u.into _)


/-- Generator cuts. -/
structure Palette (F : I → AF W H) where
  basic {X : W} : Cut F X → Prop
  hasZero : ∃ u : Cut F 0, basic u

namespace Palette

variable (p : Palette F)

/-- A sum of generators. -/
inductive Base : {X : W} → Cut F X → Prop where
| gen {X : W} {u : Cut F X} (h : p.basic u) : Base u
| plus {X Y : W} {u : Cut F X} {v : Cut F Y} : Base u → Base v → Base (u.plus v)

/-- A summand section. -/
def Row (u : Cut F X) : Prop :=
  ∃ (Y : W) (v : Cut F Y) (f : Mor X Y), p.Base v ∧ f.SplitMono ∧ v.pull f = u

/-- A projection of a section. -/
def Term (u : Cut F X) : Prop :=
  ∃ (Y : W) (v : Cut F Y) (f : Mor Y X), p.Row v ∧ Admits f ∧ v.push f = u

section
variable {p} {u : Cut F X} {v : Cut F Y}

theorem Base.row (h : p.Base u) : p.Row u :=
  ⟨_,_,_,h,split_id _,u.pull_aid⟩

theorem Row.term (h : p.Row u) : p.Term u :=
  ⟨_,_,_,h,Admits.iso (.refl _),u.push_aid⟩

theorem Base.term (h : p.Base u) : p.Term u := h.row.term

theorem Term.gen (h : p.basic u) : p.Term u := (Base.gen h).term

theorem Row.plus (h : p.Row u) (k : p.Row v) : p.Row (u.plus v) := by
  obtain ⟨_,_,_,h,hf,rfl⟩ := h
  obtain ⟨_,_,_,k,hg,rfl⟩ := k
  exact ⟨_,_,_,h.plus k,split_plus hf hg,Cut.pull_map ..⟩

theorem Term.plus (h : p.Term u) (k : p.Term v) : p.Term (u.plus v) := by
  obtain ⟨_,_,_,h,hf,rfl⟩ := h
  obtain ⟨_,_,_,k,hg,rfl⟩ := k
  exact ⟨_,_,_,h.plus k,hf.plus hg,Cut.push_map ..⟩

theorem Row.pull (h : p.Row v) {f : Mor X Y} (hf : f.SplitMono) :
    p.Row (v.pull f) := by
  obtain ⟨_,_,_,h,hg,rfl⟩ := h
  exact ⟨_,_,_,h,split_seq hf hg,(Cut.pull_pull ..).symm⟩

theorem Term.push (h : p.Term u) {f : Mor X Y} (hf : Admits f) :
    p.Term (u.push f) := by
  obtain ⟨_,_,_,h,hg,rfl⟩ := h
  exact ⟨_,_,_,h,hg.seq hf,(Cut.push_push ..).symm⟩

theorem Term.present (h : p.Term u) :
    ∃ (Z : W) (v : Cut F (bip X Z)), p.Row v ∧ v.push fst = u := by
  obtain ⟨_,_,_,h,⟨Z,e,rfl⟩,rfl⟩ := h
  rw [← Cut.push_push,Cut.push_iso]
  exact ⟨_,_,h.pull ⟨_,e.inv_hom⟩,rfl⟩

theorem Term.pull (h : p.Term v) {f : Mor X Y} (hf : f.SplitMono) :
    p.Term (v.pull f) := by
  obtain ⟨_,w,k,rfl⟩ := h.present
  rw [pull_fst]
  exact (k.pull (split_plus hf (split_id _))).term.push (Admits.proj ..)


/-- Induction principle by the four closure rules. -/
@[elab_as_elim]
theorem induction {motive : ∀ {X : W} (u : Cut F X), p.Term u → Prop}
    (h : p.Term u)
    (gen : ∀ {X : W} (u : Cut F X) (h : p.basic u), motive u (Term.gen h))
    (plus : ∀ {X Y : W} (u : Cut F X) (v : Cut F Y) (h : p.Term u) (k : p.Term v),
      motive u h → motive v k → motive _ (h.plus k))
    (pull : ∀ {X Y : W} (u : Cut F Y) (h : p.Term u) (f : Mor X Y) (hf : f.SplitMono),
      motive u h → motive _ (h.pull hf))
    (push : ∀ {X Y : W} (u : Cut F X) (h : p.Term u) (f : Mor X Y) (hf : Admits f),
      motive u h → motive _ (h.push hf)) :
    motive u h := by
  have base {Z} {w : Cut F Z} (hw : p.Base w) : motive w hw.term := by
    induction hw with
    | gen h => exact gen _ h
    | plus h k ih ik => exact plus _ _ h.term k.term ih ik
  obtain ⟨_,_,f,k,hf,rfl⟩ := h
  refine push _ k.term f hf ?_
  obtain ⟨_,_,g,k,hg,rfl⟩ := k
  exact pull _ k.term g hg (base k)
end

/-- Tags. -/
def tags : Tags W where
  tag X := {u : Cut F X // p.Term u}
  zero := ⟨_,Term.gen p.hasZero.choose_spec⟩
  plus x y := ⟨_,x.2.plus y.2⟩

abbrev cat := p.tags.cat

abbrev wire := p.tags.forget

@[instance_reducible] def label (X : p.cat) : Cut F (p.wire X) :=
  (Tags.Ob.tag X).1

theorem term (X : p.cat) : p.Term (p.label X) :=
  (Tags.Ob.tag X).2

@[instance_reducible] def of {u : Cut F X} (h : p.Term u) : p.cat :=
  ⟨X,⟨_,h⟩⟩

def panel : Panel (fun i => p.wire.seq (F i)) where
  cut i X := p.label X i
  fst i X Y := (p.label X).fst (p.label Y) i
  snd i X Y := (p.label X).snd (p.label Y) i
  inl i X Y := (p.label X).inl (p.label Y) i
  inr i X Y := (p.label X).inr (p.label Y) i

theorem closed : p.panel.Closed where
  graph {X Y} f := by
    let k := p.wire.map f
    let B := p.of ((p.term (bip X Y)).pull (split_graph k))
    let e : IsoA B X := p.tags.liftIso (.refl _)
    refine ⟨B,e,fun i => ?_⟩
    change ((F i).map (lift (aid _) (aid _ ≫ₐ k))).pull _ = _
    rw [Mor.aid_seq]
    rfl
  sum {X Y} f := by
    let k := p.wire.map f
    let B := p.of ((p.term (bip X Y)).push (Admits.sum k))
    let e : IsoA X B := p.tags.liftIso (.refl _)
    refine ⟨B,e,fun i => ?_⟩
    change ((F i).map (desc (aid _) (k ≫ₐ aid _))).push _ = _
    rw [Mor.seq_aid]
    rfl

section Close
variable (l : I → Length H ℝ) (a : Allow I) (b : Panel F)

/-- Near the reference cut in both directions. -/
def Close (u : Cut F X) : Prop :=
  u.Near l a (b.on X) (aid X) ∧ (b.on X).Near l a u (aid X)

/-- If the reference cuts have small fault along all wires,
and the basic cuts are near them, so are all terms. -/
theorem close
    (ref : ∀ {X Y} (f : Mor X Y), (b.on X).Near l a (b.on Y) f)
    (gen : ∀ {X} (u : Cut F X), p.basic u → Close l a b u)
    {u : Cut F X} (h : p.Term u) : Close l a b u := by
  induction h using Palette.induction with
  | gen u h => exact gen u h
  | plus u v _ _ ih ik =>
    rw [Close,b.on_plus,← map_aid]
    exact ⟨ih.1.map ik.1,ih.2.map ik.2⟩
  | pull u _ f hf ih =>
    obtain ⟨r,hr⟩ := hf
    constructor
    · simpa [hr] using ((u.out f).near ..).seq (ih.1.seq (ref r))
    · rw [Cut.Near.pull_iff]
      simpa using (ref f).seq ih.2
  | push u _ f hf ih =>
    obtain ⟨s,hs⟩ := hf.split
    constructor
    · rw [Cut.Near.push_iff]
      simpa using ih.1.seq (ref f)
    · simpa [hs] using (ref s).seq (ih.2.seq ((u.into f).near ..))

end Close
end Palette
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
