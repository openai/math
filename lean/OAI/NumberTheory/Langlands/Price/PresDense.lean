module

public import OAI.NumberTheory.Langlands.Price.PresComplete
public import OAI.NumberTheory.Langlands.DG.SeqEnter

/-!
# Density in a script localization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

open seq

section

variable {A D : DGCat.{0}} [Stable D] (P : Price D.triCat)

lemma stopped_square {X Y U V : Diag seq D}
    {f : X ⟶ U} {g : Y ⟶ V} {a : X ⟶ Y} {b : U ⟶ V}
    (c : IsColim f) (d : IsColim g) (e : a ≫ g = f ≫ b)
    {i : ℕ} (s : Stops i X) (h : IsIso (atV a i)) (p : ℝ) :
    P.rcost p (atV b 0) = P.rcost p (atV g i) := by
  have := c.stopped s le_rfl
  have := c.isConst.go (Nat.zero_le i)
  have := d.isConst.go (Nat.zero_le i)
  rw [← P.rcost_square p (go_naturality b (Nat.zero_le i)).symm,
    ← P.rcost_iso_comp p (atV f i), ← atV_comp, ← e, atV_comp, P.rcost_iso_comp]

lemma stopped_nat {F G : Enh A (seq ⤇ D)} (u : F ⟶ G)
    (c : ∀ x, IsColim (atV u x)) {x y : A.Obj} (v : x ⟶ y)
    {i : ℕ} (s : Stops i (F.h.obj x)) (h : IsIso (atV (F.h.map v) i)) (p : ℝ) :
    P.rcost p (((vertZero D).enh.comp G).h.map v) = P.rcost p (atV (atV u y) i) := by
  rw [DGCat.Obj.comp_h,DG.Strict.enh_h]
  exact P.stopped_square (c x) (c y) (atV_nat u v) s h p

end

variable {R D L : DGCat.{0}} [Stable D] [Stable L] {P : Price D.triCat}
    {Q : Price L.triCat} {j : Enh R D} {S : Diag seq R → Prop}

section

variable {x : (Scripts S).Obj} {E : Diag seq (Scripts S)}
    {w : E ⟶ const x}

omit [Stable D] in
lemma performed_iso (h : Exhausts w) (j : Enh R D) (i : ℕ) :
    IsIso (atV ((perform S j).h.map (atV w i)) i) := by
  unfold perform
  rw [DGCat.Obj.comp_h,DG.Strict.enh_h]
  change IsIso (atV ((j.post seq).h.map ((inputs S).h.map (atV w i))) i)
  rw [atV_post_enh]
  have := h.2 i i le_rfl
  exact j.h.map_isIso _

lemma exhaust_src (dc : P.DirectComplete) (c : ScriptCone S j)
    (h : Exhausts w) (p : P.Pres j x.val) :
    P.SRC ((c.apex.post seq).h.map w) := by
  have s : P.StrongSeq ((perform S j).ob x) := p
  have a := (s.src_iff dc).mpr (c.colim x)
  refine ⟨(isConst_const _).comp _,fun r => (a.error r).congr (fun i => ?_)⟩
  rw [atV_post_enh]
  have t : Stops i ((perform S j).h.obj (E.ob i)) := (h.1 i).comp j
  exact (P.stopped_nat c.u c.colim (atV w i) t (performed_iso h j i) r).symm

end

lemma image_closed_src {H : Enh D L}
    (d : P.Display Q H.h) (dc : P.DirectComplete) (qc : Q.DirectComplete)
    {X : Diag seq D} {Y Z : Diag seq L} {u : Y ⟶ Z}
    (c : Q.SRC u) (e : Y ≅ H.comp X) :
    H.h.essImage (Z.ob 0) := by
  have k : P.StrongSeq X :=
    d.strongSeq_comp.mp ((stable_strongSeq qc).via_iso e c.strong)
  obtain ⟨W,f,b⟩ := k.exists_src dc
  have a := d.src_comp.mpr b
  have g : Q.SRC (e.hom ≫ (H.post seq).h.map f) :=
    a.iso e.symm (Iso.refl _) (by rw [Iso.refl_hom,Category.comp_id,
      Iso.symm_hom,Iso.inv_hom_id_assoc])
  obtain ⟨i,_⟩ := (g.isColim qc).uniq (c.isColim qc)
  exact ⟨W.ob 0,⟨isoV i 0⟩⟩

theorem dense_pres [Stable R] (dc : P.DirectComplete) (qc : Q.DirectComplete)
    (c : ScriptCone S j) (s : ∀ n X, Stops n X → S X) (p : S ≤ P.Pres j)
    {F : Enh (Scripts S) L} {G : Enh L D} (sq : G.comp F = c.apex)
    (g : Q.Display P G.h)
    {H : Enh D L} (a : Enter S) (e : F.comp a.raw ≅ H.comp j)
    (d : P.Display Q H.h)
    (surj : F.h.EssSurj) : H.h.EssSurj := by
  have k (x : (Scripts S).Obj) : H.h.essImage (F.h.obj x) := by
    obtain ⟨E,w,h⟩ := exhaustion s x
    have b : Q.SRC ((F.post seq).h.map w) := by
      apply g.src_comp.mp
      have t := exhaust_src dc c h (p _ x.2)
      rw [← sq, DGCat.Obj.comp_post, DGCat.Obj.comp_h] at t
      exact t
    obtain ⟨X,u,i⟩ := c.enter_stopped a E h.1
    rw [← sq, DGCat.Obj.comp_post, DGCat.Obj.comp_h] at i
    have := g.reflectsIsomorphisms
    have : IsIso ((F.post seq).h.map u) := reflect_post (G := G) _ i
    have n : Nonempty (F.comp (a.raw.comp X) ≅ H.comp (j.comp X)) := by
      rw [← DGCat.Obj.comp_assoc, ← DGCat.Obj.comp_assoc]
      exact ⟨(X.pre L).h.mapIso e⟩
    exact image_closed_src d dc qc b ((asIso ((F.post seq).h.map u)) ≪≫ n.some)
  constructor
  intro y
  obtain ⟨x,⟨b⟩⟩ := surj.mem_essImage y
  obtain ⟨z,⟨i⟩⟩ := k x
  exact ⟨z,⟨i ≪≫ b⟩⟩

end OAI.NumberTheory.Langlands.Price
