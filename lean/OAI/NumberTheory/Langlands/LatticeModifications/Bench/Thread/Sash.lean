module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-! # Rendering at windows, where the actors are threads -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread

open Active Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {B : I → Bench} {C : Ac.{0}}
  {F : AF (thread U B) C}

/-- Rendering raw active arrows into a realization of thread wires. -/
structure Sash (D : Active F) where
  on {x y} : Arr x y → Mor (F x) (F y)
  same {x y} {f g : Arr x y} : (∀ᶠ i in U.f, f i = g i) → on f = on g
  seq {x y z} (f : Arr x y) (g : Arr y z) : on (thenDo f g) = on f ≫ₐ on g
  passive {x y} (f : Mor x y) : on (wire f) = F.map f
  wr {x y} (f : Arr x y) (z) : on (right f z) = D.wr (on f) z

namespace Sash
variable {D : Active F} (W : Sash D)

abbrev render : Renderer U B F := ⟨TFun.id _, W.on⟩

lemma genuine : W.render.Genuine D where
  same := W.same
  seq := W.seq
  passive := W.passive
  right_sq f z := by
    change D.wr (W.on f) z ≫ₐ F.map (aid _) = F.map (aid _) ≫ₐ W.on (right f z)
    simp [W.wr]


variable {x y z : thread U B}

lemma wl (x) (g : Arr y z) : W.on (left x g) = D.wl x (W.on g) := by
  have h : D.wl x (W.on g) ≫ₐ F.map (aid _) =
      F.map (aid _) ≫ₐ W.on (left x g) :=
    W.genuine.left_sq x g
  simpa using h.symm

def bank (r : (rooms U B).Region) : D.Bank where
  ok {x y} h := ∃ f : Arr x y, (U.Pred (fun i t => (B i).s.Supports t (f i)) r) ∧ W.on f = h
  map f := by
    obtain ⟨r,rfl⟩ := U.cls_surjective r
    refine ⟨wire f,?_,W.passive _⟩
    exact show Supported r (wire f) from .of_forall fun _ => (B _).s.supports_passive _ _
  seq := by
    obtain ⟨r,rfl⟩ := U.cls_surjective r
    rintro _ _ _ _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨thenDo f g,
      show Supported r (thenDo f g) from
      ((show Supported r f from h).and (show Supported r g from k)).mono fun _ b => b.1.seq b.2,
      W.seq _ _⟩
  wl := by
    obtain ⟨r,rfl⟩ := U.cls_surjective r
    rintro x _ _ _ ⟨f,h,rfl⟩
    exact ⟨left x f,
      show Supported r (left x f) from (show Supported r f from h).mono fun _ b => b.wl _,
      W.wl _ _⟩

lemma ok (r) (g : Mor (F x) (F y)) :
    (W.bank (U.cls r)).ok g ↔ ∃ f : Arr x y, Supported r f ∧ W.on f = g := Iff.rfl

def vault : D.Vault (rooms U B) where
  bank := W.bank
  mono := by
    intro r t h x y g hg
    obtain ⟨r,rfl⟩ := U.cls_surjective r
    obtain ⟨t,rfl⟩ := U.cls_surjective t
    obtain ⟨f,hf,rfl⟩ := (W.ok ..).mp hg
    exact (W.ok ..).mpr ⟨f,(hf.and ((U.cls_le ..).mp h)).mono fun _ a => a.1.mono a.2,rfl⟩
  tiny := by
    intro r x y g h
    obtain ⟨r,rfl⟩ := U.cls_surjective r
    obtain ⟨f,hf,rfl⟩ := (W.ok ..).mp h
    choose t ht hs using fun i => (B i).s.exists_tiny (f i)
    refine ⟨U.cls (fun i => t i ⊓ r i),
      (U.cls_le ..).mpr (.of_forall fun _ => inf_le_right),
      (U.store_tiny ..).mpr (.of_forall fun i => (B i).S.tiny_mono inf_le_left (ht i)),
      (W.ok ..).mpr ⟨f,hf.mono fun i a => (hs i).inf a,rfl⟩⟩
  commute := by
    intro r t x y a b f g h k e
    obtain ⟨r,rfl⟩ := U.cls_surjective r
    obtain ⟨t,rfl⟩ := U.cls_surjective t
    obtain ⟨f,hf,rfl⟩ := (W.ok ..).mp h
    obtain ⟨g,hg,rfl⟩ := (W.ok ..).mp k
    rw [Active.Commute,← W.wr,← W.wl,← W.wl,← W.wr,← W.seq,← W.seq]
    exact W.same <| ((hf.and hg).and ((U.cls_disjoint ..).mp e)).mono fun _ c =>
      (c.1.1.commute c.1.2 c.2).eq

omit W in
private lemma grow (h : wt x = wt y) :
    ∃ z : thread U B, wt z = 0 ∧ ∀ i, (B i).rank ((show thread U B from bip x z).1 i) =
      max ((B i).rank (x.1 i)) ((B i).rank (y.1 i)) := by
  let f i := (B i).rank (x.1 i)
  let g i := (B i).rank (y.1 i)
  choose u hu using fun i => (B i).has_rank (max (f i) (g i) - f i)
    (sub_nonneg.mpr (le_max_left ..))
  have k : Tendsto (fun i => (B i).rank (u i)) U.f (𝓝 0) := by
    simp_rw [hu]
    simpa [h] using ((tendsto x).max (tendsto y)).sub (tendsto x)
  let z : thread U B := ⟨u,1,k.eventually (ge_mem_nhds zero_lt_one)⟩
  refine ⟨z,tendsto_nhds_unique (tendsto z) k, fun i => ?_⟩
  change (B i).rank (bip (x.1 i) (u i)) = _
  rw [rank_bip,hu]
  exact add_sub_cancel ..


private def Near (r) (x y) :=
  ∃ e : IsoA (F x) (F y), (W.bank r).ok e.hom ∧ (W.bank r).ok e.inv

private lemma Near.symm {W : Sash D} {r} (h : Near W r x y) : Near W r y x := by
  obtain ⟨e,h,k⟩ := h
  exact ⟨e.symm,k,h⟩

private lemma Near.trans {W : Sash D} {r} (h : Near W r x y) (k : Near W r y z) :
    Near W r x z := by
  obtain ⟨e,a,b⟩ := h
  obtain ⟨g,c,d⟩ := k
  exact ⟨e.trans g,(W.bank r).seq a c,(W.bank r).seq d b⟩

private lemma near_plus (r) (x) (h : IsZeroA (F z)) :
    Near W r x (bip x z) := by
  have e := congrArg F.map (bip.total x z)
  rw [AF.map_add,AF.map_seq,AF.map_seq,h.eq_to (F.map bip.snd),Mor.zero_seq,add_zero,
    AF.map_aid] at e
  exact ⟨⟨F.map bip.inl,F.map bip.fst, by rw [← F.map_seq,bip.inl_fst,F.map_aid],e⟩,
    (W.bank r).map _,(W.bank r).map _⟩

lemma cancel (f : Arr x y) (g : Arr y x) (e : ∀ i, f i ≫ₐ g i = aid _) :
    W.on f ≫ₐ W.on g = aid _ := by
  rw [← W.seq,← F.map_aid,← W.passive]
  exact W.same (.of_forall fun i => (e i).trans ((B i).F.map_aid _).symm)

private lemma near {r} (hr : (rooms U B).Bank r)
    (h : ∀ i, (B i).rank (x.1 i) = (B i).rank (y.1 i)) : Near W r x y := by
  obtain ⟨r,rfl⟩ := U.cls_surjective r
  have ex (i) : ∃ e : IsoA ((B i).F (x.1 i)) ((B i).F (y.1 i)),
      (B i).S.Bank (r i) → (B i).s.Supports (r i) e.hom := by
    by_cases c : (B i).S.Bank (r i)
    · obtain ⟨e,k⟩ := (B i).iso_bank c (h i)
      exact ⟨e, fun _ => k⟩
    · obtain ⟨e⟩ := (B i).iso (h i)
      exact ⟨e, fun b => (c b).elim⟩
  choose e he using ex
  let f : Arr x y := fun i => (e i).hom
  let g : Arr y x := fun i => (e i).inv
  have hf : Supported r f := ((U.store_bank ..).mp hr).mono he
  have hg : Supported r g := ((U.store_bank ..).mp hr).mono fun i c => (he i c).inv
  exact ⟨⟨W.on f,W.on g,W.cancel _ _ (fun i => (e i).hom_inv),
    W.cancel _ _ (fun i => (e i).inv_hom)⟩,
    (W.ok ..).mpr ⟨_,hf,rfl⟩,(W.ok ..).mpr ⟨_,hg,rfl⟩⟩

lemma deep (h : ∀ x, wt x = 0 → IsZeroA (F x)) : W.vault.Deep wt where
  unit := (weight _ _).one
  bip := (weight _ _).add
  width := width U B
  iso {x y r} hr e := by
    obtain ⟨a,b,c⟩ := grow e
    obtain ⟨u,v,w⟩ := grow e.symm
    exact (W.near_plus r x (h a b)).trans
      ((W.near hr (fun i => (c i).trans ((max_comm ..).trans (w i).symm))).trans
        (W.near_plus r y (h u v)).symm)

lemma clear (h : ∀ x, wt x = 0 → IsZeroA (F x)) :
    W.render.Clear W.vault wt where
  toGenuine := W.genuine
  deep := W.deep h
  rank_nn := (weight _ _).nonneg
  weight _ := rfl
  holds c := (W.ok ..).mpr ⟨_,c,rfl⟩
  lift _ _ c := (W.ok ..).mp c

end Sash
end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
