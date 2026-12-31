module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.StillLine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Glow

/-!
# Tiny nick: divide a section by a tiny fee so the new section
generates on the side of the complementary fee
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open VDivR
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

open Space Set

/-- Nick d taken out of the price class L of a section with
nonvanishing locus U. -/
structure Nick (B : Bunker S) (i : B.I) (L : B.Line i)
    (U : Set (B.M i).special.space.Pt) (d e : B.Site → ℝ) : Prop where
  blade : B.Jamb i d
  guard : B.Jamb i e
  total : ∃ t, 0 < t ∧ d + e = fun _ => t
  miss : Disjoint (B.side i d) U
  shade : ∃ V, EPicR.Shade (L - B.toll i d) V ∧ B.side i e ⊆ V

variable {L : B.Line i} {U : Set (B.M i).special.space.Pt} {d e : B.Site → ℝ}

namespace Nick
variable (h : B.Nick i L U d e) (p : B.Policy)
include h

lemma pos (s) : 0 < d s + e s := by
  obtain ⟨t,ht,g⟩ := h.total
  exact ht.trans_eq (congrFun g s).symm

lemma side_guard : Glow (L - B.toll i d) (B.side i e) := by
  obtain ⟨_,r,g⟩ := h.shade
  exact (Glow.of_shade r).mono g

include p

lemma still : Still (L - B.toll i d) (B.side i e) := by
  obtain ⟨_,r,g⟩ := h.shade
  exact p.still_shade h.guard r g

lemma union_side (x) : x ∈ B.side i d ∨ x ∈ B.side i e := by
  obtain ⟨s,c⟩ := p.clasp i x
  rw [c.side h.blade,c.side h.guard]
  by_contra! g
  exact (h.pos s).not_ge (add_nonpos g.1 g.2)

lemma gain : EPicR.Shade (-B.toll i d) (B.side i e)ᶜ := by
  obtain ⟨_,_,g⟩ := h.total
  have z : B.toll i d + B.toll i e = 0 := by
    rw [← p.toll_add h.blade.has h.guard.has,g,p.toll_const]
  rw [neg_eq_of_add_eq_zero_right z]
  exact p.toll_shade h.guard

lemma glow {W} (g : Glow L W) : Glow (L - B.toll i d) (W ∪ B.side i e) := by
  intro x hx
  by_cases y : x ∈ B.side i e
  · exact h.side_guard x y
  · rw [sub_eq_add_neg]
    exact g.add (Glow.of_shade (h.gain p)) x ⟨hx.resolve_right y,y⟩

lemma weak (w : L ∈ (B.M i).special.gd.weak) :
    L - B.toll i d ∈ (B.M i).special.gd.weak := by
  refine GD.mem_weak_iff.mpr fun x => ?_
  by_cases y : x ∈ B.side i e
  · exact h.side_guard.weakAt y
  · rw [sub_eq_add_neg]
    exact add_mem (GD.mem_weak_iff.mp w x) ((h.gain p).weakAt y)

lemma move (hf : f ∈ B.moves i j) :
    B.Nick j (EPicR.pull f.map L) (ptMap f.sp ⁻¹' U) d e where
  blade := p.jamb_above h.blade (below hf)
  guard := p.jamb_above h.guard (below hf)
  total := h.total
  miss := by
    rw [p.side_move h.blade hf]
    exact h.miss.preimage _
  shade := by
    obtain ⟨V,r,g⟩ := h.shade
    rw [← p.toll_pull hf h.blade.has,← map_sub,p.side_move h.guard hf]
    exact ⟨_,r.pull f.map,preimage_mono g⟩

lemma scale {q : ℚ} (pos : 0 < q) :
    B.Nick i (q • L) U (q • d) (q • e) := by
  have pos' : (0 : ℝ) < q := by exact_mod_cast pos
  have sub {a} (ha : B.Jamb i a) : B.side i (q • a) ⊆ B.side i a :=
    p.side_sub (p.jamb_smul ha pos.le) ha (fun s g => by
      rw [Pi.smul_apply,Rat.smul_def] at g
      exact pos_of_mul_pos_right g pos'.le)
  refine ⟨p.jamb_smul h.blade pos.le,p.jamb_smul h.guard pos.le,
    ?_,h.miss.mono_left (sub h.blade),?_⟩
  · obtain ⟨t,ht,eq⟩ := h.total
    rw [← smul_add,eq]
    exact ⟨_,mul_pos pos' ht,funext fun _ => Rat.smul_def ..⟩
  · obtain ⟨V,r,g⟩ := h.shade
    refine ⟨_,?_,(sub h.guard).trans g⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ q d,p.toll_smul h.blade.has,
      Rat.cast_smul_eq_qsmul, ← smul_sub]
    exact r.smul pos

lemma thin {c : ℝ} (pos : 0 < c) (lo : ∀ s, c ≤ d s + e s)
    (hc : B.Jamb i (fun _ => c)) (hm : B.Jamb i (d ⊓ fun _ => c)) :
    B.Nick i L U (d ⊓ fun _ => c) ((fun _ => c) - (d ⊓ fun _ => c)) := by
  let b : B.Site → ℝ := fun _ => c
  let m := d ⊓ b
  have hg := p.jamb_sub hc hm inf_le_right
  have hr := p.jamb_sub h.blade hm inf_le_left
  refine ⟨hm,hg,⟨c,pos,add_sub_cancel ..⟩,
    h.miss.mono_left (p.side_sub hm h.blade (fun _ t => t.trans_le (min_le_left ..))),?_⟩
  obtain ⟨V,w,sub⟩ := h.shade
  have e' : L - B.toll i m = (L - B.toll i d) + B.toll i (d-m) := by
    rw [p.toll_sub h.blade.has hm.has,sub_add_sub_cancel]
  refine ⟨_,e'.symm ▸ w.add (p.toll_shade hr),?_⟩
  intro x hx
  obtain ⟨s,k⟩ := p.clasp i x
  have lt : d s < c := by simpa using (k.side hg).mp hx
  have both : 0 < e s ∧ ¬0 < d s - min (d s) c :=
    ⟨by linarith [lo s],by rw [min_eq_left lt.le,sub_self]; exact lt_irrefl _⟩
  exact ⟨sub ((k.side h.guard).mpr both.1),fun r => both.2 ((k.side hr).mp r)⟩

end Nick

lemma lines_comp {k : B.I} (g : (B.M j).Transplant (B.M k))
    (f : (B.M i).Transplant (B.M j)) (L) :
    EPicR.pull (g.comp f).map L = EPicR.pull g.map (EPicR.pull f.map L) :=
  EPicR.pull_comp g.map f.map L

lemma pre_comp {k : B.I} (g : (B.M j).Transplant (B.M k))
    (f : (B.M i).Transplant (B.M j)) (U) :
    ptMap (g.comp f).sp ⁻¹' U = ptMap g.sp ⁻¹' (ptMap f.sp ⁻¹' U) := by
  ext
  simp only [mem_preimage,Farm.Transplant.comp_sp,ptMap_comp]

namespace Policy
variable (p : B.Policy)
include p

lemma nick_int {l : EPic (B.M i).special.gd} (cut : l.Cut U) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ d e,
      B.Nick j (EPicR.pull f.map (RealCoeff.of l)) (ptMap f.sp ⁻¹' U) d e := by
  obtain ⟨j,f,hf,d,e,V,F,_⟩ := p.tuple i _ _ (fun _ : Unit => cut)
  refine ⟨j,f,hf,_,_,p.jamb F.eff,p.jamb F.complement,?_,?_,?_⟩
  · obtain ⟨q,pos,eq⟩ := F.total
    rw [← map_add,eq,map_rat_smul,B.fee_scalar]
    exact ⟨q * B.depth j,mul_pos (by exact_mod_cast pos) (p.positive _),
      funext fun _ => Rat.smul_def ..⟩
  · unfold side
    rw [p.rep_fee,F.product ()]
    exact disjoint_left.mpr (fun _ hx g => g.2 hx)
  · unfold side toll
    rw [p.rep_fee,p.rep_fee]
    exact ⟨_,F.shade (),fun x hx => by obtain ⟨_,h⟩ := mem_iUnion.mp (F.cover hx); exact h⟩

lemma nick_base (sh : EPicR.Shade L U) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ d e,
      B.Nick j (EPicR.pull f.map L) (ptMap f.sp ⁻¹' U) d e := by
  obtain ⟨n,hn,l,eq,cut⟩ := sh
  obtain ⟨j,f,hf,d,e,h⟩ := p.nick_int cut
  rw [← eq,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ] at h
  have pos : (0 : ℚ) < n := by exact_mod_cast hn
  have t := h.scale p (inv_pos.mpr pos)
  rw [inv_smul_smul₀ pos.ne'] at t
  exact ⟨_,_,hf,_,_,t⟩

lemma nick_spread (hf : f ∈ B.moves i j)
    (h : B.Nick j (EPicR.pull f.map L) (ptMap f.sp ⁻¹' U) d e)
    {k} (g : B.Below j k) {f'} (hf' : f' ∈ B.moves i k) :
    B.Nick k (EPicR.pull f'.map L) (ptMap f'.sp ⁻¹' U) d e := by
  obtain ⟨t,ht⟩ := g
  rw [p.uniq hf' (p.comp ht hf),lines_comp,pre_comp]
  exact h.move p ht

lemma nick (sh : EPicR.Shade L U) {ε : ℝ} (pos : 0 < ε) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ d e,
      B.Nick j (EPicR.pull f.map L) (ptMap f.sp ⁻¹' U) d e ∧ ∀ s, d s ≤ ε := by
  obtain ⟨j,f,hf,d,e,h⟩ := p.nick_base sh
  obtain ⟨t,ht,eq⟩ := h.total
  obtain ⟨c,hc,cpos,cl⟩ := p.small_jamb j (lt_min pos ht)
  have := p.neBot
  obtain ⟨k,g,m⟩ := ((B.eventually_below j).and
    (p.eventually_jamb (p.latch_inf h.blade.latch hc.latch))).exists
  obtain ⟨f',hf'⟩ := p.trans (below hf) g
  have lo s : c ≤ d s + e s :=
    ((lt_min_iff.mp cl).2.trans_eq (congrFun eq s).symm).le
  exact ⟨_,_,hf',_,_,
    (p.nick_spread hf h g hf').thin p cpos lo (p.jamb_above hc g) m,
    fun s => (min_le_right ..).trans (lt_min_iff.mp cl).1.le⟩

lemma eventually_nick (sh : EPicR.Shade L U) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j in B.skyfilter, ∀ f ∈ B.moves i j, ∃ d e,
      B.Nick j (EPicR.pull f.map L) (ptMap f.sp ⁻¹' U) d e ∧ ∀ s, d s ≤ ε := by
  obtain ⟨j,f,hf,d,e,h,lo⟩ := p.nick sh pos
  exact (B.eventually_below j).mono fun _ g _ hf' =>
    ⟨_,_,p.nick_spread hf h g hf',lo⟩

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
