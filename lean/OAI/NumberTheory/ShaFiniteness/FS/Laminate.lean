module

public import OAI.NumberTheory.ShaFiniteness.FS.MaskDef
public import OAI.NumberTheory.ShaFiniteness.FS.Eval
public import OAI.NumberTheory.ShaFiniteness.FS.Res

/-!
# Layered presentation of slot masks

We prepare a finite layering argument showing that the rate on each mask
agrees with calibration. On a single layer (no kernels of restriction),
we use tissues: one fine register cut for each branch. With more layers,
we pull back a laminated subspace along restriction, within a tissue.
All the operations building masks respect this presentation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS


variable {S : FS D} {s t : S.menu}

namespace Mask

/-- One register cut per branch. -/
structure Tissue (S : FS D) where
  cut : D.Br → S.tape.Cut
  fine (σ) : S.Fine (cut σ)

namespace Tissue
variable (X Y : Tissue S) {T : D.Bop}

def realize (s) := (S.slot s).patch fun σ => S.view s (X.cut σ)

theorem branch (s σ) : (S.slot s).branch σ (X.realize s) =
    (S.slot s).branch σ (S.view s (X.cut σ)) :=
  (S.slot s).branch_patch ..

theorem split (s) : (S.slot s).Split (X.realize s) := (S.slot s).split_patch _

def diag {A} (h : S.Fine A) : Tissue S := ⟨fun _ => A,fun _ => h⟩

@[simp] theorem realize_diag {A} (h : S.Fine A) (s) :
    (diag h).realize s = S.view s A :=
  (S.tie.split s h.good).iSup_branch

theorem res (h : t.val.Thin s.val) : (S.res s t).map (X.realize s) = X.realize t := by
  unfold realize BAction.patch
  rw [Stage.Obj.Hom.map_iSup]
  simp_rw [S.res_branch h,(X.fine _).res_view h]


def ker (h : T.Rat) : Tissue S where
  cut σ := X.cut σ ⊓ (S.tape.act (T σ)).comap (Y.cut σ)
  fine σ := (X.fine σ).inf ((Y.fine σ).comap (h σ))

def img (h : T.Rat) : Tissue S where
  cut σ := (S.tape.act (T σ)).map (X.cut σ) ⊔ Y.cut σ
  fine σ := ((X.fine σ).map (h σ)).sup (Y.fine σ)

theorem realize_ker (s) (h : T.Rat) : (X.ker Y h).realize s =
    X.realize s ⊓ ((S.slot s).act T).comap (Y.realize s) := by
  apply ((X.ker Y h).split s).eq_of_branch_eq ((X.split s).inf ((Y.split s).comap h))
  intro σ
  rw [branch,(S.slot s).branch_K σ (X.split s) (Y.split s) h,X.branch,Y.branch]
  have hx := (X.fine σ).good
  have hy := (Y.fine σ).good
  dsimp only [ker]
  rw [S.tie.view_inf s hx (hy.comap (h σ)),S.tie.view_comap s hy (h σ)]
  exact (S.slot s).branch_K σ (S.tie.split s hx) (S.tie.split s hy)
    (D.rat_lift (h σ))


theorem realize_img (s) (h : T.Rat) : (X.img Y h).realize s =
    ((S.slot s).act T).map (X.realize s) ⊔ Y.realize s := by
  apply ((X.img Y h).split s).eq_of_branch_eq (((X.split s).map h).sup (Y.split s))
  intro σ
  rw [branch,(S.slot s).branch_I σ h,X.branch,Y.branch]
  have hx := (X.fine σ).good
  have hy := (Y.fine σ).good
  dsimp only [img]
  rw [S.tie.view_sup s (hx.map (h σ)) hy,S.tie.view_map s hx (h σ)]
  exact (S.slot s).branch_I σ (D.rat_lift (h σ)) _ _

end Tissue

/-- Indicated slots are successively thinner. -/
def Sheet (s : S.menu) (ts : List S.menu) : Prop :=
  (s :: ts).Pairwise fun a b => b.val.Thin a.val

theorem Sheet.tail {l} (h : Sheet s (t :: l)) : Sheet t l := (List.pairwise_cons.mp h).2

theorem Sheet.thin {l} (h : Sheet s (t :: l)) : t.val.Thin s.val :=
  (List.pairwise_cons.mp h).1 _ (List.mem_cons_self ..)

/-- Lamination. -/
def Layers (s : S.menu) : List S.menu → (S.slot s).obj.Cut → Prop
  | [], A => ∃ X : Tissue S, X.realize s = A
  | t :: ts, A => ∃ (X : Tissue S) (B : _), Layers t ts B ∧ B ≤ X.realize t ∧
      X.realize s ⊓ (S.res s t).comap B = A


namespace Layers

open Stage.Obj

section
variable {C : Stage} {X Y : C.Obj} {r : X ⟶ₒ Y} {f : X ⟶ₒ X} {g : Y ⟶ₒ Y}

omit [TapeTheory] in
private theorem img_lift (h : r.comp f = g.comp r) {A B : X.Cut}
    (k : r.map (A ⊓ f.comap B) = r.map A ⊓ g.comap (r.map B))
    {U V : Y.Cut} (hu : U ≤ r.map A) (hv : V ≤ r.map B) :
    (f.map A ⊔ B) ⊓ r.comap (g.map U ⊔ V) =
      f.map (A ⊓ r.comap U) ⊔ (B ⊓ r.comap V) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup (f.map_mono inf_le_left) inf_le_left) ?_)
  · have comm x : r (f x) = g (r x) := DFunLike.congr_fun h x
    intro x hx
    obtain ⟨p,q⟩ := Cut.mem_inf.mp hx
    obtain ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩ := Cut.mem_sup.mp p
    obtain ⟨_,⟨u,hu',rfl⟩,v,hv',e⟩ := Cut.mem_sup.mp (Hom.mem_comap.mp q)
    change g u + v = r (f a + b) at e
    rw [map_add, comm] at e
    have e' : g (u - r a) = r b - v := by rw [map_sub]; linear_combination (norm := abel) e
    obtain ⟨c,⟨hc,hc'⟩,rc⟩ : u - r a ∈ r.map (A ⊓ f.comap B) := by

      rw [k]
      refine ⟨(r.map A).sub_mem (hu hu') (r.map_mem ha), ?_⟩
      change g _ ∈ r.map B
      rw [e']
      exact (r.map B).sub_mem (r.map_mem hb) (hv hv')
    change r c = _ at rc
    refine Cut.mem_sup.mpr ⟨_,⟨a+c,⟨A.add_mem ha hc,?_⟩,rfl⟩, b - f c,
      ⟨B.sub_mem hb hc',?_⟩,?_⟩
    · change r (a+c) ∈ U
      rwa [map_add,rc, add_sub_cancel]
    · change r (b-f c) ∈ V
      rwa [map_sub,comm,rc,e',sub_sub_cancel]
    · change f (a+c) + (b - f c) = f a + b
      rw [map_add]
      abel
  · rw [← r.gc, r.map_sup, ← Hom.comp_map, h, Hom.comp_map,
      r.map_inf_comap, r.map_inf_comap]
    exact sup_le_sup (g.map_mono inf_le_right) inf_le_right
end


variable {l : List S.menu}

theorem grade {X Y} (hx : Layers s l X) (hy : Layers s l Y) (h : Sheet s l)
    {T : D.Bop} (r : T.Rat) :
    Layers s l (X ⊓ ((S.slot s).act T).comap Y) ∧
      Layers s l (((S.slot s).act T).map X ⊔ Y) := by
  induction l generalizing s with
  | nil =>
    rw [Layers] at hx hy
    rw [Layers,Layers]
    obtain ⟨A,rfl⟩ := hx
    obtain ⟨B,rfl⟩ := hy
    exact ⟨⟨_,A.realize_ker B _ r⟩,⟨_,A.realize_img B _ r⟩⟩
  | cons t l ih =>
    rw [Layers] at hx hy
    rw [Layers,Layers]
    obtain ⟨A,U,hU,hu,rfl⟩ := hx
    obtain ⟨B,V,hV,hv,rfl⟩ := hy
    obtain ⟨k,i⟩ := ih hU hV h.tail
    refine ⟨⟨A.ker B r,_,k,?_,?_⟩,⟨A.img B r,_,i,?_,?_⟩⟩

    · rw [A.realize_ker]
      exact inf_le_inf hu (Hom.comap_mono _ hv)
    · rw [A.realize_ker,Hom.comap_inf,Hom.comap_inf, ← Hom.comp_comap, ← S.res_act h.thin r,
        Hom.comp_comap]
      exact inf_inf_inf_comm ..
    · rw [A.realize_img]
      exact sup_le_sup (Hom.map_mono _ hu) hv
    · rw [A.realize_img]
      rw [← A.res h.thin] at hu
      rw [← B.res h.thin] at hv
      refine img_lift (S.res_act h.thin r) ?_ hu hv
      rw [← A.realize_ker B s r,Tissue.res _ h.thin,A.realize_ker,
        A.res h.thin,B.res h.thin]

theorem tissue (X : Tissue S) (h : Sheet s l) : Layers s l (X.realize s) := by
  induction l generalizing s with
  | nil => rw [Layers]; exact ⟨_,rfl⟩
  | cons t l ih =>
    rw [Layers]
    refine ⟨X,_,ih h.tail,le_rfl,inf_eq_left.mpr ?_⟩
    rw [← (S.res s t).gc,X.res h.thin]

theorem view {X} (k : S.Fine X) (h : Sheet s l) : Layers s l (S.view s X) := by
  simpa using tissue (.diag k) h

theorem bot (h : Sheet s l) : Layers s l ⊥ := by simpa using view S.fine_bot h

theorem top (h : Sheet s l) : Layers s l ⊤ := by simpa using view S.fine_top h


theorem suffix (ht : t ∈ l) (h : Sheet s l) : Layers s l (S.res s t).ker := by
  induction l generalizing s with
  | nil => simp at ht
  | cons u l ih =>
    rw [Layers]
    use Tissue.diag S.fine_top
    simp only [Tissue.realize_diag,view_top,le_top,top_inf_eq,true_and]
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,bot h.tail,rfl⟩
    · refine ⟨_,ih ht h.tail,?_⟩
      rw [← S.res_comp ((List.pairwise_cons.mp h.tail).1 t ht) h.thin]
      rfl

end Layers


variable {X : (S.slot s).obj.Cut}

/-- All sufficiently detailed sheets work. -/
theorem eventually_layers (h : S.Mask s X) :
    ∀ᶠ ts : Finset S.menu in atTop,
      ∀ l : List S.menu, Sheet s l →
        (∀ t ∈ ts, t.val.Thin s.val → t ∈ l) → Layers s l X := by
  classical
  induction h with
  | bot => exact Eventually.of_forall fun _ _ k _ => .bot k
  | top => exact Eventually.of_forall fun _ _ k _ => .top k
  | view h => exact Eventually.of_forall fun _ _ k _ => .view h k
  | ker t h =>
    filter_upwards [eventually_finset_mem_atTop t] with ts ht l k sub
    exact .suffix (sub t ht h) k
  | inf _ _ hx hy =>
    filter_upwards [hx,hy] with ts hx hy l k sub
    simpa using ((hx l k sub).grade (hy l k sub) k D.rat_one).1
  | sup _ _ hx hy =>
    filter_upwards [hx,hy] with ts hx hy l k sub
    simpa using ((hx l k sub).grade (hy l k sub) k D.rat_one).2
  | map _ r ih =>
    filter_upwards [ih] with ts ih l k sub
    simpa using ((ih l k sub).grade (.bot k) k r).2
  | comap _ r ih =>
    filter_upwards [ih] with ts ih l k sub
    simpa using ((Layers.top k).grade (ih l k sub) k r).1


/-- Presentation on one sheet. -/
theorem layers (h : S.Mask s X) : ∃ l, Sheet s l ∧ Layers s l X := by
  classical
  obtain ⟨ts,hts⟩ := h.eventually_layers.exists
  let r (a b : S.menu) := b.val.t ≤ a.val.t
  have : Std.Total r := ⟨fun _ _ => le_total ..⟩
  have : IsTrans _ r := ⟨fun _ _ _ h k => le_trans k h⟩
  let l := (ts.filter fun t => t.val.Thin s.val).toList.insertionSort r
  have mem t : t ∈ l ↔ t ∈ ts ∧ t.val.Thin s.val := by simp [l]
  have thin t (ht : t ∈ l) := ((mem t).mp ht).2
  have sheet : Sheet s l := by
    refine List.pairwise_cons.mpr ⟨thin,?_⟩
    refine (List.pairwise_insertionSort r _).imp_of_mem ?_
    intro a b ha hb hab
    exact ⟨(thin b hb).1.trans (thin a ha).1.symm,hab⟩
  exact ⟨l,sheet,hts l sheet fun t i j => (mem t).mpr ⟨i,j⟩⟩

end Mask
end FS
end OAI.NumberTheory.ShaFiniteness
