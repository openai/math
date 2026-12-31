module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
import OAI.NumberTheory.Langlands.HallShift
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inversion
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Translocation
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Inverting row checks with subcuts

For each j, take a cut in the slower wire Xⱼ. The positive insertion
estimate on the row with copies (targets Z via multiplier wires Yⱼ)
gives enough rank robustly on these cuts. Namely, even through a
trim of the multiplier, insert with a joint rotor. The tested row loses
little rank, hence likewise after restricting to the cuts; this
restricted rank lower bounds the inserted row image.

So we can invert: already finitely many columns per j (with number
controlled) through the cuts achieve almost this rank.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Tender

open scoped Ac
open PIT Supply Shuttle Inversion

variable {B : Bench} {H : Heart}

variable {p : Lamp B}

lemma ready (r : p.Full) (w : p.eye.Power) : Ready w where
  coherent := by
    apply w.coherent
    intro Z; obtain ⟨X,q,h⟩ := r.roof Z; exact ⟨X, ⟨Sq.epi q h⟩⟩
  cover := r.roof
  cocover Z := by
    obtain ⟨X,q,h⟩ := r.roof Z
    obtain ⟨g,k⟩ := r.rich.rows q.ker q.ker.proj
    rw [Sb.ker_proj] at k
    obtain ⟨i,hi⟩ := h.exists_desc _ k.ge
    refine ⟨X,i,Mor.monic_iff_ker.mpr (h.pull_injective ?_)⟩
    rw [← Mor.ker_seq, hi, k, Mor.pull_bot]
  rich := r.rich
  spread := r.spread
  supply := r.supply

section
variable (clear : p.τ = 0)
include clear

lemma clear_deep (X) : p.deep X = ⊥ := by
  rw [Lamp.deep,clear]
  exact Mor.range_zero ..

lemma clear_cost {X Y} (f : Mor X Y) :
    p.cost.cost f = (len p.C).rk (p.eval.map f) / p.eye.scale := by
  have q X : (p.deep X).proj.Monic := Mor.monic_iff_ker.mpr (by rw [Sb.ker_proj,clear_deep clear])
  have u : p.unit = p.factor * p.eye.scale := by
    rw [Lamp.unit,Lamp.ν,← (len p.C).rk_proj, (len p.C).rk_monic (q _)]
    change _ * len p.C (p.eye.eval _) = _
    rw [p.eye.len_eval,B.rank_unit,mul_one]
  change p.factor * (len p.C).rk (p.eval.map f ≫ₐ (p.deep _).proj) / p.unit = _
  rw [u, (len p.C).rk_seq_monic _ (q _), mul_div_mul_left _ _ p.pos.ne']

public lemma clear_loss {X Y} (f : Mor X Y) :
    len p.C (p.eval X) - (len p.C).rk (p.eval.map f) =
      p.eye.scale * p.cost.loss f := by
  rw [Cost.loss,clear_cost clear,mul_sub,mul_div_cancel₀ _ p.eye.scale_pos.ne']
  exact congrArg (· - _) (p.eye.len_eval X)

lemma clear_deficit {X Y} (f : Mor X Y) :
    len p.C (p.eval Y) - (len p.C).rk (p.eval.map f) =
      p.eye.scale * p.cost.deficit f := by
  rw [Cost.deficit,clear_cost clear,mul_sub,mul_div_cancel₀ _ p.eye.scale_pos.ne']
  exact congrArg (· - _) (p.eye.len_eval Y)

end

variable {J : Type} [Fintype J]

section

variable (w : p.eye.Power)

def reach {X Y Z} (L : Sb (p.eye.eval X)) (f : Mor (X ⊗ₒ Y) Z) :=
  w.T.map L.incl (aid Y) ≫ₐ w.interp f

lemma insert_reach {X Y Z} (L : Sb (p.eye.eval X)) (f : Mor (X ⊗ₒ Y) Z)
    {D E} (g : Mor D (Y ⊗ₒ E)) :
    w.T.insert g (reach w L f) ≫ₐ (w.move Z E).hom =
      (w.T.map L.incl (aid D) ≫ₐ (w.move X D).hom) ≫ₐ p.eye.eval.map (Insert.one f g) := by
  have i : w.T.insert g (reach w L f) = w.T.map L.incl (aid D) ≫ₐ w.T.insert g (w.interp f) := by
    simpa only [reach, Mor.seq_aid, w.T.map_aid] using insert_comp w.T g (w.interp f) L.incl (aid _)
  rw [i, Mor.seq_assoc, w.interp_insert, Mor.seq_assoc]; rfl

lemma inserted (clear : p.τ = 0) {X Y : J → B.N} {Z}
    (L : ∀ j, Sb (p.eye.eval (X j))) (f : ∀ j, Mor (X j ⊗ₒ Y j) Z)
    {D E} (g : ∀ j, Mor D (Y j ⊗ₒ E)) (hD : B.rank D = 1) :
    (∑ j, (len p.C).sb (L j)) - p.eye.scale * p.cost.loss (Insert.row f g)
      ≤ (len p.C).rk (bipro.desc fun j => w.T.insert (g j) (reach w (L j) (f j))) := by
  let pre := bipro.map fun j => w.T.map (L j).incl (aid D) ≫ₐ (w.move (X j) D).hom
  let k := pre ≫ₐ (p.eye.eval.biproIso _).inv
  have fee : (len p.C).rk k = ∑ j, (len p.C).sb (L j) := by
    unfold k pre
    rw [(len _).rk_seq_monic _ (p.eye.eval.biproIso _).inv_monic, (len _).rk_bipro_map]
    exact Finset.sum_congr rfl fun j _ => by
      rw [(len _).rk_seq_monic _ (w.move _ _).hom_monic, rk_map w _ hD, (len _).rk_incl]
  have sq : k ≫ₐ p.eye.eval.map (Insert.row f g) =
      (bipro.desc fun j => w.T.insert (g j) (reach w (L j) (f j))) ≫ₐ (w.move Z E).hom := by
    unfold k pre Insert.row
    rw [Mor.seq_assoc, AF.biproIso_desc, bipro.map_desc, bipro.desc_seq]
    exact congrArg bipro.desc (funext fun j => (insert_reach ..).symm)
  have t := (len p.C).le_rk_seq_add k (p.eye.eval.map (Insert.row f g))
  rw [fee,sq,(len p.C).rk_seq_monic _ (w.move _ _).hom_monic] at t
  rw [← clear_loss clear]
  unfold Lamp.eval
  linarith only [t]

lemma robust (r : p.Full) (clear : p.τ = 0)
    {X Y : J → B.N} {Z}
    (L : ∀ j, Sb (p.eye.eval (X j))) (f : ∀ j, Mor (X j ⊗ₒ Y j) Z)
    {k : J → ℕ} {η e b}
    (row : Insert.Row p.cost f k (some η) e)
    (budget : b ≤ (∑ j, k j * (len p.C).sb (L j)) - p.eye.scale * e) :
    Robust w (fun j => reach w (L j) (f j)) (p.eye.scale * η) b := by
  intro E hE P q hq
  have ok j : Insert.OK p.cost (some η) (q j) := .inr
    ⟨η,rfl,(mul_le_mul_iff_right₀ p.eye.scale_pos).mp
      ((clear_deficit clear _).symm.le.trans (hq j))⟩
  obtain ⟨v,hv⟩ := r.supply (bipro fun j : (i : J) × Fin (k i) => P j.1)
  apply le_trans _ (through_le w _ (ready r w).coherent q Sigma.fst (Insert.leg v) hv.rank)
  let g := fun j : (i : J) × Fin (k i) => Insert.through (q j.1) (Insert.leg v j)
  apply le_trans _ (inserted w clear (fun j => L j.1) (fun j => f j.1) g hv.rank)
  apply budget.trans
  apply sub_le_sub
  · rw [Fintype.sum_sigma]
    simp
  exact mul_le_mul_of_nonneg_left (row q hE ok v hv) p.eye.scale_pos.le

end

@[expose] public def beam (e : B.Eye H) {X Y Z : B.N}
    (f : Mor (X ⊗ₒ Y) Z) (a : Mor (e.eval (tUnit B.N)) (e.eval X)) :
    Mor (e.eval Y) (e.eval Z) :=
  e.eval.map (tLUnit _).inv ≫ₐ e.active.wr a Y ≫ₐ e.eval.map f

lemma reaches (w : p.eye.Power) {X Y Z} (L : Sb (p.eye.eval X)) (f : Mor (X ⊗ₒ Y) Z)
    (a : Mor (p.eye.eval (tUnit B.N)) L.obj) :
    (w.T.map a (aid Y) ≫ₐ reach w L f).range ≤
      (beam p.eye f (a ≫ₐ L.incl)).range := by
  have comp : w.T.map (a ≫ₐ L.incl) (aid Y) =
      w.T.map a (aid Y) ≫ₐ w.T.map L.incl (aid Y) := (w.T.right Y).map_seq ..
  unfold reach Bench.Eye.Power.interp beam
  rw [← Mor.seq_assoc, ← comp]
  have epi := (p.eye.eval.iso (tLUnit Y)).inv_epic
  change _ ≤ ((p.eye.eval.iso _).inv ≫ₐ _).range
  rw [epi.range_seq, ← Mor.seq_assoc]
  erw [w.wr_eq (a ≫ₐ L.incl), Mor.seq_assoc]
  exact Mor.range_seq_le ..

public lemma invertRow (r : p.Full) (clear : p.τ = 0)
    {X Y : J → B.N} {Z}
    (L : ∀ j, Sb (p.eye.eval (X j))) (f : ∀ j, Mor (X j ⊗ₒ Y j) Z)
    {k : J → ℕ} {η e b}
    (row : Insert.Row p.cost f k (some η) e)
    (budget : b ≤ (∑ j, k j * (len p.C).sb (L j)) - p.eye.scale * e)
    {δ} (hd : 0 < δ) (hdη : 2*δ ≤ p.eye.scale * η)
    {ε} (he : Fintype.card J * (2*δ) ≤ ε) {n : ℕ} (hn : b - ε ≤ n * δ) :
    ∃ a : ∀ t : J × Fin n, Mor (p.eye.eval (tUnit B.N)) (p.eye.eval (X t.1)),
      (∀ t, (a t).range ≤ L t.1) ∧
      b - ε ≤ (len p.C).sb (Finset.univ.sup fun t => (beam p.eye (f t.1) (a t)).range) := by
  obtain ⟨w⟩ := r.runs
  obtain ⟨a,h⟩ := invert w _ (ready r w) (robust w r clear L f row budget) hd hdη he hn
  refine ⟨fun t => a t ≫ₐ (L t.1).incl,
    fun t => (Mor.range_seq_le ..).trans (L t.1).range_incl.le, ?_⟩
  exact h.trans ((len _).sb_mono (desc_le_iff.mpr fun t =>
    (reaches w ..).trans (Finset.le_sup (f := fun u =>
      (beam p.eye (f u.1) (a u ≫ₐ (L u.1).incl)).range) (Finset.mem_univ t))))

/-
Transferring beams when irradiating by a passive extra. In the
application this is vacuum insertion for the difference with the
principal word.
-/

section
variable (e : B.Eye H) {X Y Z U V D : B.N}

public lemma beam_wr
    (f : Mor (X ⊗ₒ Y) Z) (a : Mor (e.eval (tUnit B.N)) (e.eval X)) (S : B.N) :
    e.active.wr (beam e f a) S = beam e ((tAssoc ..).inv ≫ₐ f ▷ₐ S) a := by
  have square :
      e.active.wr (e.active.wr a Y) S =
        e.eval.map (tAssoc ..).hom ≫ₐ e.active.wr a _ ≫ₐ e.eval.map (tAssoc ..).inv := by
    rw [← Mor.seq_assoc]
    erw [← e.active.wr_assoc]
    rw [Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid]
  unfold beam
  rw [Active.wr_seq, Active.wr_seq, Active.wr_passive, Active.wr_passive, square, e.eval.map_seq]
  have start : (tLUnit Y).inv ▷ₐ S ≫ₐ (tAssoc ..).hom = (tLUnit _).inv := by strings
  simp only [Mor.seq_assoc, ← start, AF.map_seq]

public lemma beam_slide
    {f : Mor (X ⊗ₒ Y) Z} {g : Mor (X ⊗ₒ U) V} {i : Mor Y U} {j : Mor Z V}
    (h : f ≫ₐ j = X ◁ₐ i ≫ₐ g)
    (a : Mor (e.eval (tUnit B.N)) (e.eval X)) :
    beam e f a ≫ₐ e.eval.map j = e.eval.map i ≫ₐ beam e g a := by
  unfold beam
  rw [Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, h, e.eval.map_seq]
  erw [raₐ% e.active.wr_natural a i]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc (e.eval.map i), ← e.eval.map_seq, ← e.eval.map_seq]
  have natural :
      (tLUnit Y).inv ≫ₐ _ ◁ₐ i = i ≫ₐ (tLUnit U).inv := by strings
  rw [natural]

lemma insert_slide
    {f : Mor (X ⊗ₒ Y) Z} {g : Mor (X ⊗ₒ U) V}
    {i : Mor (Y ⊗ₒ D) U} {j : Mor (Z ⊗ₒ D) V}
    (h : f ▷ₐ D ≫ₐ j = (tAssoc ..).hom ≫ₐ X ◁ₐ i ≫ₐ g)
    {R S} (p : Mor R (D ⊗ₒ S))
    (a : Mor (e.eval (tUnit B.N)) (e.eval X)) :
    e.active.wr (beam e f a) R ≫ₐ e.eval.map (Insert.one j p) =
      e.eval.map (Insert.one i p) ≫ₐ e.active.wr (beam e g a) S := by
  rw [beam_wr, beam_wr]
  apply beam_slide
  calc
    _ = (tAssoc ..).inv ≫ₐ (X ⊗ₒ Y) ◁ₐ p ≫ₐ
          (tAssoc ..).inv ≫ₐ (f ▷ₐ D ≫ₐ j) ▷ₐ S := by unfold Insert.one; strings
    _ = _ := by rw [h]; unfold Insert.one; strings

end

omit [Fintype J] in
lemma cyl_sup (e : B.Eye H) (w : e.Power)
    {X} (D : B.N) (z : J → Sb (e.eval X)) (s : Finset J) :
    w.cyl D (s.sup z) = s.sup (fun j => w.cyl D (z j)) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Finset.sup_empty]; exact w.cyl_bot D
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, w.cyl_sup, ih]

public lemma pad (e : B.Eye H) (w : e.Power)
    {X : J → B.N} {Y : B.N} (D : B.N) (z : ∀ j, Mor (e.eval (X j)) (e.eval Y)) :
    (len H.C).sb (Finset.univ.sup fun j => (e.active.wr (z j) D).range) =
      (len H.C).sb (Finset.univ.sup fun j => (z j).range) * B.rank D := by
  rw [← w.cyl_sz, cyl_sup]
  simp only [← Mor.push_top,w.cyl_push,w.cyl_top]

public lemma radiate (r : p.Full) (clear : p.τ = 0)
    {X Y U : J → B.N} {Z V D : B.N}
    {f : ∀ k, Mor (X k ⊗ₒ Y k) Z} {g : ∀ k, Mor (X k ⊗ₒ U k) V}
    (i : ∀ k, Mor (Y k ⊗ₒ D) (U k)) {j : Mor (Z ⊗ₒ D) V}
    (h : ∀ k, f k ▷ₐ D ≫ₐ j = (tAssoc ..).hom ≫ₐ X k ◁ₐ i k ≫ₐ g k)
    {ε} (single : Insert.Single p.cost j none ε)
    (a : ∀ k, Mor (p.eye.eval (tUnit B.N)) (p.eye.eval (X k))) :
    (len p.C).sb (Finset.univ.sup fun k => (beam p.eye (f k) (a k)).range)
        - p.eye.scale * ε ≤
      (len p.C).sb (Finset.univ.sup fun k => (beam p.eye (g k) (a k)).range) := by
  obtain ⟨w⟩ := r.runs
  let u := aid (D ⊗ₒ tUnit B.N)
  obtain ⟨v,hv⟩ := r.supply (D ⊗ₒ tUnit B.N)
  let d := Insert.through u v.val
  let q := p.eye.eval.map (Insert.one j d)
  have cost : (len p.C).sb q.ker ≤ p.eye.scale * ε := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (single u B.rank_unit (.inl ⟨_,Mor.aid_seq _⟩) v hv) p.eye.scale_pos.le)
    rw [← clear_loss clear]
    exact le_sub_iff_add_le.mpr ((len _).ker_add_rk q).le
  let left := fun k => beam p.eye (f k) (a k)
  let right := fun k => beam p.eye (g k) (a k)
  let L := Finset.univ.sup (fun k => (p.eye.active.wr (left k) v.carrier).range)
  let R := Finset.univ.sup (fun k =>
    (p.eye.active.wr (right k) (tUnit B.N ⊗ₒ v.carrier)).range)
  have le : q.push L ≤ R := by
    rw [Mor.push_le_iff]
    refine Finset.sup_le (fun k hk => Mor.push_le_iff.mp ?_)
    unfold q left
    rw [← Mor.range_seq, insert_slide _ (h k)]
    exact (Mor.range_seq_le ..).trans
      (Finset.le_sup (f := fun k => (p.eye.active.wr (right k) _).range) hk)
  have bound : (len p.C).sb L - p.eye.scale * ε ≤ (len p.C).sb R := by
    rw [← (len _).sb_push_add q L, sub_le_iff_le_add]
    exact add_le_add ((len _).sb_mono le) (((len _).sb_mono inf_le_right).trans cost)
  unfold L R at bound
  rw [pad _ w, pad _ w, B.rank_tensor, B.rank_unit, one_mul,hv.rank,mul_one,mul_one] at bound
  exact bound

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Tender
