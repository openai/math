module

public import OAI.NumberTheory.Langlands.RawPP.Model.Code
public import OAI.NumberTheory.Langlands.RawPP.Model.RelModel

/-!
# Interpreting graphs in codes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

universe u

variable {C : Ac.{u}} {S : RawPP C} {M : Model.{u,u} S}
  {X Y Z : C} {A : S.Box X} {B : S.Box Y} {D : S.Box Z}
  {E : M.Code A} {F : M.Code B} {G : M.Code D}

namespace Model.Code

/-- A relation depicts a function of represented elements. -/
def Shows (E : M.Code A) (F : M.Code B) (r : S.pred (bip X Y)) (f : E.El → F.El) : Prop :=
  ∀ x y, M.mem r (M.pair x y) ↔ ∃ u, E.rep x u ∧ F.rep y (f u)

namespace Shows

variable {r : S.pred (bip X Y)} {f : E.El → F.El} (h : E.Shows F r f)
  {x : M.El X} {y : M.El Y} {u : E.El}

include h

theorem iff_rep (hx : E.rep x u) : M.mem r (M.pair x y) ↔ F.rep y (f u) := by
  rw [h]
  exact ⟨fun ⟨_,he,a⟩ => E.unique he hx ▸ a, fun a => ⟨_,hx,a⟩⟩

theorem map_zero : f 0 = 0 :=
  F.unique ((h.iff_rep E.zero).mp (by simp)) F.zero

theorem map_add (u v : E.El) : f (u+v) = f u + f v := by
  obtain ⟨x,hx⟩ := E.surj u
  obtain ⟨x',hx'⟩ := E.surj v
  obtain ⟨y,hy⟩ := F.surj (f u)
  obtain ⟨y',hy'⟩ := F.surj (f v)
  apply F.unique _ (F.add hy hy')
  rw [← h.iff_rep (E.add hx hx'), ← M.pair_add_pair]
  exact M.add_mem ((h.iff_rep hx).mpr hy) ((h.iff_rep hx').mpr hy')

theorem maps : S.Maps A B r where
  dom := (M.eq_iff ..).mpr fun x => by
    rw [M.mem_dom, E.dom]
    constructor
    · rintro ⟨y,e⟩
      obtain ⟨u,hx,_⟩ := (h ..).mp e
      exact ⟨_,hx⟩
    · rintro ⟨u,hx⟩
      obtain ⟨y,e⟩ := F.surj (f u)
      exact ⟨_,(h.iff_rep hx).mpr e⟩
  ran := (M.le_iff ..).mpr fun y hy => by
    obtain ⟨x,e⟩ := (M.mem_ran ..).mp hy
    obtain ⟨_,_,k⟩ := (h ..).mp e
    exact F.hi k
  ker := (M.le_iff ..).mpr fun x hx => by
    rw [M.mem_ker, h.iff_rep ((E.ker _).mp hx), h.map_zero]
    exact F.zero
  mulVal := (M.eq_iff ..).mpr fun y => by
    rw [M.mem_mulVal, h.iff_rep E.zero, h.map_zero, F.ker]

theorem unique_fun {g} (k : E.Shows F r g) : f = g := by
  funext u
  obtain ⟨x,hx⟩ := E.surj u
  obtain ⟨y,hy⟩ := F.surj (f u)
  exact F.unique hy ((k.iff_rep hx).mp ((h.iff_rep hx).mpr hy))

theorem unique_rel {s} (k : E.Shows F s f) : r = s := by
  rw [M.eq_iff, M.forall_bip]
  exact fun _ _ => (h ..).trans (k ..).symm

end Shows
end Model.Code

theorem Maps.exists_shows {r} (h : S.Maps A B r) (E : M.Code A) (F : M.Code B) :
    ∃ f, E.Shows F r f := by
  have point (u : E.El) :
      ∃ v, ∀ {x}, E.rep x u → ∀ y, M.mem r (M.pair x y) ↔ F.rep y v := by
    obtain ⟨x,hx⟩ := E.surj u
    obtain ⟨y,e⟩ := (M.mem_dom r x).mp (h.dom.symm ▸ E.hi hx)
    obtain ⟨v,hy⟩ := (F.dom y).mp (M.mono h.ran ((M.mem_ran ..).mpr ⟨_,e⟩))
    refine ⟨v, fun {x'} hx' y' => ?_⟩
    have e' : M.mem r (M.pair x' y) := by
      have hk : M.mem r (M.pair (x-x') 0) :=
        (M.mem_ker ..).mp (M.mono h.ker ((E.sub_lo_iff hx).mpr hx'))
      simpa [M.pair_sub_pair] using M.sub_mem e hk
    rw [← F.sub_lo_iff hy, ← h.mulVal, M.mem_mulVal]
    constructor <;> intro k <;> simpa [M.pair_sub_pair] using M.sub_mem e' k
  choose f hf using point
  refine ⟨f, fun x y => ⟨fun e => ?_, fun ⟨u,hx,k⟩ => (hf u hx y).mpr k⟩⟩
  obtain ⟨u,hx⟩ := (E.dom x).mp (by rw [← h.dom, M.mem_dom]; exact ⟨_,e⟩)
  exact ⟨_,hx,(hf u hx y).mp e⟩

namespace Graph

/-- Evaluate between chosen codes. -/
noncomputable def act (r : S.Graph A B) (E : M.Code A) (F : M.Code B) :
    E.El → F.El :=
  (r.maps.exists_shows E F).choose

theorem shows (r : S.Graph A B) (E : M.Code A) (F : M.Code B) :
    E.Shows F r.rel (r.act E F) :=
  (r.maps.exists_shows E F).choose_spec

@[ext] theorem ext {r s : S.Graph A B} (h : r.rel = s.rel) : r = s := by
  cases r; cases s; cases h; rfl

theorem ext_act (E : M.Code A) (F : M.Code B) {r s : S.Graph A B}
    (h : ∀ u, r.act E F u = s.act E F u) : r = s :=
  ext ((r.shows E F).unique_rel (by rw [funext h]; exact s.shows E F))

end Graph

end OAI.NumberTheory.Langlands.RawPP
