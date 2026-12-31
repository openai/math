module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Rich
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.TileRaise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Represent

open SealCell GermFamily

variable {K L : Shape} {R E : DGCat.{0}}
  (q : Strict R E) (k : K ⟶ L)

abbrev demand : Demand E.bar := Demand.yoneda (key q.enh)

lemma key_post (x : Diag K R) :
    key ((q.post K).obj x) = key x ≫ key q.enh := by
  rw [← key_comp,Strict.enh_comp]

lemma lifts_iff (y : Diag L E) :
    Lifts k (demand q) (key y) ↔ Raise q k y := by
  constructor
  · intro h a e
    obtain ⟨w,u,v⟩ := h (key a) (show key a ≫ _ = _ by
      rw [← key_post,e, ← key_pull])
    obtain ⟨x,rfl⟩ := all_run w
    exact ⟨x,key_inj ((key_pull k x).trans u), key_inj ((key_post q x).trans v)⟩
  · intro h w e
    obtain ⟨a,rfl⟩ := all_run w
    have l : (q.post K).obj a = along k y := key_inj (by rw [key_post,key_pull]; exact e)
    obtain ⟨x,rfl,j⟩ := h a l
    exact ⟨key x,(key_pull k x).symm,(key_post q x).symm.trans (congrArg key j)⟩

variable {B : SealBase} {s : Seal B} {m : Seal.Mode} [Stable R] [Stable E]

lemma stock_raise (h : Stock s m) (hq : q.Fib) (F : Enh s.S E)
    (l : ∀ t : Tile B.I m, ∀ x, Allow s.price t x → Raise q t.incl (F.comp x)) :
    Raise q (key s.gen) F := by
  rw [← lifts_iff]
  apply h.built
  · intro K L k hk u
    obtain ⟨x,rfl⟩ := all_run u
    exact (lifts_iff ..).mpr (raise_morita hq k hk.1 hk.2 x)
  · intro t u w
    obtain ⟨x,rfl⟩ := all_run u
    rw [← key_comp,lifts_iff]
    exact l t x (h.allow t x w)

end Represent

section Lift

open SealCell

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
  {D E : DGCat.{0}}

variable {K : Shape} {p : Enh D E}

lemma Model.seed (r : Model p) {x : Diag K D} {y : Diag K E} (e : Nonempty (p.comp x ≅ y)) :
    ∃ a, (r.q.post K).obj a = y ∧ Nonempty (r.u.enh.comp a ≅ x) := by
  obtain ⟨z,⟨i⟩⟩ := diagram_either r.weak x
  let j : (r.q.post K).obj z ≅ y :=
    (r.compatible_obj z).some.symm ≪≫ (p.post K).h.mapIso i ≪≫ e.some
  obtain ⟨a,v,_,k,_⟩ := (r.fib.post K).lift_h j.hom (by infer_instance)
  exact ⟨a,k,⟨(r.u.enh.post K).h.mapIso (asIso v).symm ≪≫ i⟩⟩

theorem Stock.lift [StrictifyLaw] [Stable D] [Stable E] (h : Stock s m)
    {F : Enh s.S E} {x : Diag B.K D}
    (k : s.Ready m p F) (e : Nonempty (p.comp x ≅ F.comp s.gen)) :
    ∃ G : Enh s.S D, Nonempty (p.comp G ≅ F) ∧ Nonempty (G.comp s.gen ≅ x) := by
  obtain ⟨r⟩ := model p
  obtain ⟨a,w,i⟩ := r.seed e
  obtain ⟨G,rfl,rfl⟩ := stock_raise r.q h r.fib F (tile_raise h.complete k r) a w
  refine ⟨_,r.compatible_obj G,?_⟩
  rw [DGCat.Obj.comp_assoc]
  exact i

end Lift

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
