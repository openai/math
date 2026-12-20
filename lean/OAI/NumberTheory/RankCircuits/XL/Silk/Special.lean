module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Sampling
public import OAI.NumberTheory.RankCircuits.XL.Silk.Cone
public import OAI.NumberTheory.RankCircuits.XL.Silk.Project
public import OAI.NumberTheory.RankCircuits.XL.Silk.Vertical

/-! # The special fiber and its vertical parameter -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

universe u
variable {F : Type u} [Field F]
variable {R m E P I S M : Span F} {X Y Z t a b c : F} {d r n : ℕ}

variable {k C : Type u} [Field k] [CommRing C]
variable {ν : F → k} {π : F → C} {ι : k →+* C} {θ η : F}

lemma Spoke.primitive_image (s : Spoke R m r θ) (hr : 0 < r) (p : Projects R m ν) :
    IsPrimitiveRoot (ν θ) r := by
  have e (i : ℕ) : ν θ ^ i = 1 ↔ θ ^ i - 1 ∈ m := by
    rw [←p.pow s.unit.mem,←p.one,p.same (p.box.pow_mem s.unit.mem i) p.box.one_mem]
  exact .mk_of_lt _ hr ((e _).mpr s.pow)
    (fun i hi lt => mt (e i).mp (s.lower i hi lt))

namespace Rees
variable (h : Rees R m E X Y Z t d r)
include h

lemma samples (p : Projects R m ν) (q : Projects E (E * ⌜t⌝) π)
    (compat : ∀ x ∈ R, ι (ν x) = π x) :
    Samples ι (π X) (π Z) := by
  intro a b nb
  obtain ⟨a,ha,rfl⟩ := p.onto a
  obtain ⟨b,hb,rfl⟩ := p.onto b
  have ub : UnitAt R b := by silk only [h.point,hb,mt (p.ker b hb).mpr nb]
  obtain ⟨J,pk,proper,ht,hx,hz⟩ := h.sample ha ub
  obtain ⟨D,_,π',q'⟩ := h.box.projects pk
  obtain ⟨φ,e⟩ := q.map q' le_rfl (by silk only [pk,ht])
  refine ⟨D,inferInstance,q'.nontrivial proper,φ,?_⟩
  rw [compat a ha,compat b hb,e X h.X_mem,e Z h.Z_mem,e a (h.le ha),e b (h.le hb)]
  exact ⟨(q'.same h.X_mem (h.le ha)).mpr hx,(q'.same h.Z_mem (h.le hb)).mpr hz⟩

lemma cone (s : Spoke R m r θ) (p : Projects R m ν)
    (q : Projects E (E * ⌜t⌝) π) (compat : ∀ x ∈ R, ι (ν x) = π x) :
    Cone ι (π X) (π Y) (π Z) d r (ν θ) where
  big := h.petal.big
  tame := by
    rw [←p.nat]
    exact mt (p.ker _ (p.box.nat_mem r)).mp h.petal.tame
  split v _ k hk := by
    obtain ⟨a,ha,rfl⟩ := p.onto v
    obtain ⟨b,hb,e⟩ := h.petal.split a ha k hk
    exact ⟨ν b, by rw [←p.pow hb, (p.same ha (p.box.pow_mem hb k)).mpr e]⟩
  root := s.primitive_image (Nat.zero_lt_of_lt h.petal.big) p
  relation := by
    obtain ⟨a,b,ua,ub,e⟩ := h.tied
    refine ⟨ν a,ν b,(p.unit_send ua).ne,(p.unit_send ub).ne,?_⟩
    have hy := h.box.pow_mem h.Y_mem r
    have hx := h.box.pow_mem h.X_mem r
    have hz := h.box.pow_mem h.Z_mem (d*r)
    have ha := h.le ua.mem
    have hb := h.le ub.mem
    rw [compat a ua.mem,compat b ub.mem,←q.pow h.X_mem,←q.pow h.Y_mem,←q.pow h.Z_mem,
      ←q.mul ha hx,←q.mul hb hz,←q.add (h.box.mul_mem ha hx) (h.box.mul_mem hb hz),
      q.same hy (add_mem (h.box.mul_mem ha hx) (h.box.mul_mem hb hz)),sub_add_eq_sub_sub]
    silk only [e,h.center,h.knot_le,h.box]
  generates T base hx hy hz u := by
    obtain ⟨S,b,m⟩ := q.subring T
    have t0 : π t = 0 := q.vanishes (by silk only [h.box])
    have le : E ≤ S := (h.gen_iff b).mpr
      ⟨fun a ha => (m a).mpr ⟨h.le ha,compat a ha ▸ base (ν a)⟩,
        (m t).mpr ⟨h.t_mem,t0.symm ▸ T.zero_mem⟩,
        (m X).mpr ⟨h.X_mem,hx⟩,(m Y).mpr ⟨h.Y_mem,hy⟩,(m Z).mpr ⟨h.Z_mem,hz⟩⟩
    obtain ⟨v,hv,rfl⟩ := q.onto u
    exact ((m v).mp (le hv)).2
  samples := h.samples p q compat

lemma vertical {L : Type u} [Field L] (q : Projects E (E * ⌜t⌝) π)
    {j : C →+* L} (inj : Function.Injective j) (c : Sealed (imageSpan j)) :
    ∃ ρ, Vertical E t ρ (imageSpan j) ∧ ∀ x ∈ E, ρ x = j (π x) := by
  have a := q.post j
  refine a.vertical h.ne ?_ ?_ h.noeth c
  · refine Span.ext (fun x => ?_)
    rw [a.mem_pull,Span.mem_zero,map_eq_zero_iff _ inj]
    exact ⟨fun ⟨hx,e⟩ => (q.ker x hx).mp e,fun hx => ⟨q.le hx,q.vanishes hx⟩⟩
  · refine Span.ext (fun b => ?_)
    rw [a.send_mem le_rfl,mem_imageSpan]
    refine ⟨fun ⟨x,_,e⟩ => ⟨π x,e⟩, ?_⟩
    rintro ⟨x,rfl⟩
    obtain ⟨y,hy,rfl⟩ := q.onto x
    exact ⟨y,hy,rfl⟩

theorem realization (s : Spoke R m r θ) (he : η ∈ R)
    (hn : 0 < n) {w : Twist}
    (hw : (η = 1 ∧ w = Twist.scalar n) ∨ (η = θ ∧ w = Twist.norm r)) :
    ∃ (L : Type u) (_ : Field L) (G : Span L) (ρ : F → L) (τ : L ≃+* L),
      Vertical E t ρ G ∧ Burns G τ n w ∧
      (∀ x ∈ R, τ (ρ x) = ρ x) ∧
      τ (ρ X) = ρ X ∧ τ (ρ Y) = ρ η * ρ Y ∧ τ (ρ Z) = ρ Z := by
  obtain ⟨k,_,ν,p⟩ := h.point.maxAt.projects
  obtain ⟨C,_,π,q⟩ := h.box.projects h.pocket
  obtain ⟨ι,compat⟩ := p.map q h.le h.center
  obtain ⟨L,_,j,τ,inj,b,X',Y',Z',c,burns⟩ :=
    (h.cone s p q compat).realize (w := w) (η := π η) hn
      (hw.imp (fun ⟨e,w⟩ => ⟨by rw [e,q.one],w⟩)
        (fun ⟨e,w⟩ => ⟨by rw [e,compat _ s.unit.mem],w⟩))
  obtain ⟨ρ,v,e⟩ := h.vertical q inj c
  refine ⟨L,inferInstance,imageSpan j,ρ,τ,v,burns v.noeth_G,?_⟩
  rw [e X h.X_mem,e Y h.Y_mem,e Z h.Z_mem,e η (h.le he)]
  exact ⟨fun x hx => by rw [e x (h.le hx),←compat x hx,b],X',Y',Z'⟩

end Rees

end OAI.NumberTheory.RankCircuits.XL.Silk
